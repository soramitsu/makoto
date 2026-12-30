import HostMixedShutdownJointInterval

/-! Split an actual timed replay at its first listener turn.
    Earlier turns preserve their exact effects under the allowance
    computed at that turn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

variable {s j u : Signal.Joint} {n : Nat} {xs : List Nat} {ks : List Turn}

theorem firstListener (hit : replay p level minimum slice worker m j ks = some (u,n))
    (required : (ks.map Prod.snd).all background ≠ true) :
    ∃ front rest now k before after paid more,
      ks = front ++ (now,k)::rest ∧ (front.map Prod.snd).all background = true ∧
      replay p level minimum slice worker m j front = some (before,paid) ∧
      Signal.slot (route before now k) = 1 ∧
      step p level minimum slice worker m before now k = some after ∧
      replay p level minimum slice worker m after rest = some (u,more) ∧
      n = paid + (increments m before (route before now k) + more) := by
  induction ks generalizing j n with
  | nil => exact False.elim (required rfl)
  | cons t ks ih =>
    obtain ⟨now,k⟩ := t
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨v,first,_,added,tail,rfl,rfl⟩ := hit
    by_cases other : background k = true
    · have restNeeded : (ks.map Prod.snd).all background ≠ true :=
        fun yes => required (by simp [other,yes])
      obtain ⟨front,rest,tick,choice,before,after,paid,more,split,all,seen,index,go,last,total⟩ :=
        ih tail restNeeded
      refine ⟨(now,k)::front,rest,tick,choice,before,after,
        increments m j (route j now k) + paid,more,by rw [split];rfl,by simp [other,all],
        ?_,index,go,last,by omega⟩
      simp only [replay,first,seen,Option.bind_eq_bind,Option.bind_some]
      rfl
    refine ⟨[],ks,now,k,j,v,0,added,rfl,rfl,rfl,?_,first,tail,by omega⟩
    rw [routeSlot]
    cases k with
    | select i _ => exact Classical.byContradiction (fun ne => other (bne_iff_ne.mpr ne))
    | signal => exact False.elim (other rfl)
    | _ => rfl

theorem turnTrace {before after : Signal.Joint} {now : Nat} {k : Signal.Choice}
    (origin : Signal.Origins p worker m)
    (all : (ks.map Prod.snd).all background = true)
    (hit : replay p level minimum slice worker m j ks = some (before,n))
    (go : step p level minimum slice worker m before now k = some after) :
    Signal.Trace p worker (clock level minimum slice before) m j
      (ks.map Prod.snd ++ [route before now k]) after :=
  Signal.Tree.Finite.concatenate (workersTrace all hit origin _)
    (.move go (moved go origin) .done)

#print axioms firstListener
#print axioms turnTrace
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
