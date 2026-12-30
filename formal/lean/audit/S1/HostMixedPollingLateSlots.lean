import HostMixedPollingRetainCount
import HostMixedPollingTrace

/-! A read writes at most slot 30. A refused launch can update
    through 43. All declared destinations of the following shutdown
    therefore remain empty, even across repeated launches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget}
    {a u v w child : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling
variable {s : Store} {total : Nat} {status prior : Int} {flag : Bool}

open Listener.Configured.Reply
variable {d : Again.Increment} {lim cost budget : Raw.Budget} {out : Outcome}

def LateSlots (f : Func) (v : Mutex.Start) : Prop :=
  ∀ i, 44 ≤ i → i < f.locals.length → (store v).locals[i]? = some empty

theorem LateSlots.available (h : LateSlots f v) (size : 44 < f.locals.length) :
    HostLive.available (store v) 44 = true := by
  rw [HostLive.available,h 44 (by decide) size]

theorem LateSlots.granted {id : Tasks.TaskId} (h : LateSlots f v)
    (hit : send p b worker v = some (u,child)) (res : Resumed p lim u (some id) w) :
    LateSlots f w := by
  have state := res.state.trans (Listener.Configured.sent hit).memory
  intro i lo bound
  unfold store
  rw [state]
  exact h i lo bound

theorem LateSlots.declined (h : LateSlots f v) (hit : send p b worker v = some (u,child))
    (res : Resumed p lim u none a) (call : Refusal.Requested p cost a status d)
    (last : Refusal.Rejoined p budget d prior w) : LateSlots f w := by
  have state := res.state.trans (Listener.Configured.sent hit).memory
  intro i lo bound
  unfold store
  rw [last.data,call.data]
  simp [Refusal.receipt,Refusal.put,Machine.put,EchoCounter.put,Refusal.saved,Refusal.closed,
    Refusal.update,HostLive.write,state,show 40 ≠ i by omega,show 41 ≠ i by omega,
    show 42 ≠ i by omega,show 43 ≠ i by omega]
  exact h i lo bound

theorem Trace.lateSlots (trace : Trace p level minimum slice worker t w u status out)
    (fresh : LateSlots f w) : LateSlots f out.back ∧ LateSlots f out.yes :=
  ⟨fresh.declined trace.sent trace.refused trace.request trace.rejoin,
    fresh.granted trace.sent trace.granted⟩

theorem Next.lateSlots (h : Next p f body l fd cap total v)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark) (ops : Tail f l hi lo)
    (openCap : cap = 0 ∨ total < cap) (fresh : LateSlots f v) (wide : 14 ≤ slice)
    (read : Response.attempt p level minimum slice v = some (flag,w,status)) :
    LateSlots f w := by
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+14 ≤ b.steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  have late : v.ctrl.ticks+due cap+8 ≤ b.steps := by
    unfold due
    split <;> omega
  intro i lo bound
  have gt : 31 ≤ i := by omega
  have received := (highResult (store v) cap (answer v fd) i gt).trans (fresh i lo bound)
  by_cases failed : answer v fd < 0
  · obtain ⟨hit,_,_,_⟩ := Count.errorResult (a := fixedAt v) h.base h.live loop src
      failed openCap (by omega : v.ctrl.ticks+due cap+5 ≤ b.steps) false
    rw [h.enter] at hit
    cases Option.some.inj (read.symm.trans (carryRead hit v.aux))
    exact received
  obtain ⟨hit,_,_⟩ := Count.socketResult (a := fixedAt v) h.base h.live loop src ops
    openCap (Int.not_lt.mp failed) late false
  rw [h.enter] at hit
  cases Option.some.inj (read.symm.trans (carryRead hit v.aux))
  exact (highUpdate _ total i gt).trans received

#print axioms LateSlots.available
#print axioms LateSlots.granted
#print axioms LateSlots.declined
#print axioms Trace.lateSlots
#print axioms Next.lateSlots
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
