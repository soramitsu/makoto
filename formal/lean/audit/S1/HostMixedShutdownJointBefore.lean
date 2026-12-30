import HostMixedShutdownJointExact
import HostWorkerJointBefore

/-! At depth zero no state is inspected. At every positive depth,
    recompute the allowance from the current listener and check all
    live responses and progress. This does not require the service
    or any particular schedule to terminate. -/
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

def before (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Nat → Signal.Joint → Bool
  | 0,_ => true
  | n+1,j =>
    let d := clock level minimum slice j
    Signal.Tree.Finite.inspect p worker d m j &&
      (Signal.Tree.moves p worker d m j).all (before p level minimum slice worker m n)

def AllReady (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    Signal.Tree.Ready p worker (clock level minimum slice u) m u

theorem exactPrefix (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    before p level minimum slice worker m n j = true ↔
      ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
        ks.length < n → Signal.Tree.Ready p worker (clock level minimum slice u) m u := by
  induction n generalizing j xs with
  | zero => simp [before]
  | succ n ih =>
    rw [before,Bool.and_eq_true,Signal.Tree.Finite.inspected origin paid.rows,List.all_eq_true]
    constructor
    · rintro ⟨here,children⟩ ks u added hit len
      cases ks with
      | nil =>
        cases hit
        exact here
      | cons head ks =>
        obtain ⟨now,k⟩ := head
        simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
          Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨v,take,_,a,rest,rfl,rfl⟩ := hit
        have paid' := ((moved take origin).paid law paid).1
        exact (ih paid').mp (children v (Signal.Tree.enumerated origin paid.rows take))
          _ _ _ rest (Nat.lt_of_succ_lt_succ len)
    intro all
    refine ⟨all [] j 0 rfl (Nat.zero_lt_succ _),?_⟩
    intro t mem
    obtain ⟨k,hit,ev⟩ := Signal.Tree.picked origin mem
    apply (ih (ev.paid law paid).1).mpr
    intro ks u added rest len
    have first : step p level minimum slice worker m j 0 k = some t := by
      rw [step,routeSame origin hit]
      exact hit
    have run : replay p level minimum slice worker m j ((0,k)::ks) =
        some (u,increments m j (route j 0 k) + added) := by
      simp only [replay,first,rest,Option.bind_eq_bind,Option.bind_some]
      rfl
    exact all _ _ _ run (Nat.succ_lt_succ len)

theorem unbounded (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    (∀ n, before p level minimum slice worker m n j = true) ↔
      AllReady p level minimum slice worker m j := by
  constructor
  · intro checks ks u added hit
    exact (exactPrefix origin law paid).mp (checks (ks.length+1)) ks u added hit
      (Nat.lt_succ_self _)
  intro all n
  exact (exactPrefix origin law paid).mpr fun ks u added hit _ => all ks u added hit

theorem throughPrefix (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ok : complete p level minimum slice worker m n j = true) :
    ∀ depth, before p level minimum slice worker m depth j = true :=
  (unbounded origin law paid).mpr fun _ _ _ hit => ((exactBound origin law paid).mp ok _ _ _ hit).2

#print axioms exactPrefix
#print axioms unbounded
#print axioms throughPrefix
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
