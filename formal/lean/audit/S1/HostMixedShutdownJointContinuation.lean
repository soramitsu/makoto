import HostMixedShutdownJointAfter

/-! A replay after a handoff prefix begins from the resulting pool,
    with the actual listener clock. Count wrapping additions on the
    two pieces separately before joining their traces. -/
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

variable {t : Signal.Joint} {a : Nat} {ls : List Turn}

theorem replayJoined
    (first : replay p level minimum slice worker m j ks = some (u,added))
    (last : replay p level minimum slice worker m u ls = some (t,a)) :
    replay p level minimum slice worker m j (ks ++ ls) = some (t,added+a) := by
  induction ks generalizing j added with
  | nil =>
    cases first
    simpa using last
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at first
    obtain ⟨v,take,_,n,rest,rfl,rfl⟩ := first
    simp only [List.cons_append,replay,take,ih rest,Option.bind_eq_bind,Option.bind_some,
      Nat.add_assoc]
    rfl

theorem AllReady.suffix (all : AllReady p level minimum slice worker m j)
    (hit : replay p level minimum slice worker m j ks = some (u,added)) :
    AllReady p level minimum slice worker m u :=
  fun _ _ _ rest => all _ _ _ (replayJoined hit rest)

#print axioms replayJoined
#print axioms AllReady.suffix
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
