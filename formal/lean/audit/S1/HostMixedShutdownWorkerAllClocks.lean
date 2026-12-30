import HostMixedShutdownWorkerLatest

/-! Every branch is a time shift of the same counter state.
    Even for preceding locks, the search reuses the same source
    cursor, host answers and world for all callback durations. -/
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

namespace Workers
open Mutex.Accept
open Continuous.Early (Covers longest atomic prior)
variable {n d l : Nat} {a : Continuous.Counter} {w : Mutex.Start}

theorem allClocks (paid : d ≤ w.ctrl.ticks)
    (hit : longest p worker n w = some (a,l)) :
    ∃ rows, arrivals p worker n (Early.start d w) = some rows ∧ Covers rows a d l := by
  induction n using Nat.strongRecOn generalizing w l d with
  | ind n ih =>
    rw [longest] at hit
    rw [arrivals]
    cases site : locate p worker w with
    | none => simp [site] at hit
    | some plan =>
      have left := Early.located paid site
      cases plan with
      | retire => simp [site] at hit
      | add i =>
        cases add : Continuous.counter p worker i w with
        | none => simp [site,add] at hit
        | some row =>
          simp [site,add] at hit
          obtain ⟨rfl,rfl⟩ := hit
          obtain ⟨found,room⟩ := Early.count paid add
          refine ⟨[Early.atomic d row],by simp [left,found],?_⟩
          intro x mem
          exact ⟨d,Nat.le_refl _,by omega,room,List.mem_singleton.mp mem⟩
      | lock i =>
        cases n with
        | zero => simp [site] at hit
        | succ k =>
          simp only [site,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
            Calls.guarded,pure,Option.some.injEq,Prod.exists,Prod.mk.injEq] at hit
          obtain ⟨r,found,_,one,final,locks,next,rfl,rfl⟩ := hit
          obtain ⟨request,room⟩ := Early.request paid found
          have option : ∀ t, 21 ≤ t → t ≤ 23 →
              ∃ rows, arrivals p worker k (Continuous.back (Early.lock d r) t) = some rows ∧
                Covers rows final d (locks+1) := by
            intro t low high
            obtain ⟨eq,ok⟩ := Early.resumed room high
            rw [eq]
            obtain ⟨rows,ran,cover⟩ := ih k (Nat.lt_succ_self k) ok next
            exact ⟨rows,ran,cover.more low⟩
          obtain ⟨xs,first,hx⟩ := option 21 (by decide) (by decide)
          obtain ⟨ys,second,hy⟩ := option 22 (by decide) (by decide)
          obtain ⟨zs,third,hz⟩ := option 23 (by decide) (by decide)
          refine ⟨_,?_,hx.join hy hz⟩
          have id : (Early.lock d r).request.id = 1 := one
          simp [left,request,guard,id,first,second,third]

#print axioms allClocks
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
