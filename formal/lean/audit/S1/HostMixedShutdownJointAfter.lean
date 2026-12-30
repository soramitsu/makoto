import HostMixedShutdownJointEarliest
import HostMixedShutdownJointPaid

/-! The allowance is recomputed after each successful turn. Any
    accepted depth therefore covers the remaining depth after a
    chosen prefix, including a prefix ending at a blocked parent. -/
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

theorem afterPrefix (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (pass : before p level minimum slice worker m n j = true)
    (hit : replay p level minimum slice worker m j ks = some (u,added)) :
    before p level minimum slice worker m (n-ks.length) u = true := by
  induction ks generalizing j xs n added with
  | nil =>
    cases hit
    exact pass
  | cons head ks ih =>
    cases n with
    | zero => simp only [Nat.zero_sub,before]
    | succ n =>
      obtain ⟨now,k⟩ := head
      simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,take,_,a,rest,rfl,rfl⟩ := hit
      rw [before,Bool.and_eq_true,List.all_eq_true] at pass
      have child := pass.2 v (Signal.Tree.enumerated origin paid.rows take)
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih ((moved take origin).paid law paid).1 child rest

theorem AllReady.after (all : AllReady p level minimum slice worker m j)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (paid : Signal.Paid p worker j.pool xs)
    (hit : replay p level minimum slice worker m j ks = some (u,added)) :
    AllReady p level minimum slice worker m u := by
  have next := ((recorded origin hit).paid law paid).1
  apply (unbounded origin law next).mp
  intro n
  have pass := (unbounded origin law paid).mpr all (n+ks.length)
  simpa only [Nat.add_sub_cancel] using afterPrefix origin law paid pass hit

#print axioms afterPrefix
#print axioms AllReady.after
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
