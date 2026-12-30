import HostMixedPollingClose
import HostMixedPollingRejoined
import HostMixedFirstHeaders

/-! The actual send reached after a finite retry prefix gives
    two loop entries. Both retain the incremented count, while
    the refusal records the close and charges the failure cell. -/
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
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u v w : Mutex.Start} {t s₀ : Mutex.Table} {z : SetupSpans} {base : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop} {cap : Nat}
    {mark : Spans} {hi lo : Schema.Span}

namespace Polling

structure AloneAt (t : Mutex.Table) (a : Mutex.Start) : Prop where
  one : Only t a
  bound : 1 < t.tasks.next
  counter : t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩

theorem AloneAt.after (init : AloneAt t a)
    (chain : Response.Retry p level minimum slice t a n s₀ v) : AloneAt s₀ v := by
  induction chain with
  | first => exact init
  | more _ _ ih => exact ⟨ih.one.resume _,ih.bound,ih.counter⟩

open Listener.Configured.Reply (Resumed)
open Listener.Configured.Reply.Refusal (Requested Rejoined)

structure Outcome where
  child : Mutex.Start
  no : Mutex.Start
  yes : Mutex.Start
  payment : Again.Increment
  back : Mutex.Start

structure Trace (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (s : Mutex.Table) (w u : Mutex.Start) (status : Int) (out : Outcome) : Prop where
  sent : send p ⟨w.ctrl.ticks+5,level⟩ worker w = some (u,out.child)
  refused : Resumed p (time level minimum slice (Mutex.Accept.back u none)) u none out.no
  granted : Resumed p (time level minimum slice (Mutex.Accept.back u (some s.tasks.next)))
    u (some s.tasks.next) out.yes
  request : Requested p (time level minimum slice out.no) out.no status out.payment
  rejoin : Rejoined p (time level minimum slice (out.payment.resume 42 (EchoCounter.word 0)))
    out.payment 0 out.back

theorem Trace.unique {out other : Outcome} {status : Int}
    (left : Trace p level minimum slice worker t w u status out)
    (right : Trace p level minimum slice worker t w u status other) : out = other := by
  obtain ⟨c,n,y,d,r⟩ := out
  obtain ⟨c',n',y',d',r'⟩ := other
  have sameChild : c = c' := (Prod.mk.inj (Option.some.inj (left.sent.symm.trans right.sent))).2
  have sameNo : n = n' :=
    (Prod.mk.inj (Option.some.inj (left.refused.result.symm.trans right.refused.result))).2
  have sameYes : y = y' :=
    (Prod.mk.inj (Option.some.inj (left.granted.result.symm.trans right.granted.result))).2
  subst c' n' y'
  have samePay : d = d' := Option.some.inj (left.request.check.symm.trans right.request.check)
  subst d'
  have sameReturn : r = r' := Option.some.inj (left.rejoin.check.symm.trans right.rejoin.check)
  subst r'
  rfl

def Outcome.denial (out : Outcome) (s : Mutex.Table) (u : Mutex.Start) :=
  (FirstPair.raised (FirstPair.declined s u out.child out.no) out.payment 0).resume 1 10 out.back

def Outcome.grant (out : Outcome) (s : Mutex.Table) (u : Mutex.Start) :=
  FirstPair.admitted s u out.child out.yes

structure Continued (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap : Nat) (s : Mutex.Table) (w u : Mutex.Start) (out : Outcome) : Prop where
  single : Next p f body l fd cap 1 out.back
  shared : Next p f body l fd cap 1 out.yes
  effects : FirstPair.Restored s (out.denial s u) w out.back 0
  live : FirstPair.Live (out.grant s u) s.tasks.next out.yes out.child

def Outcome.safe (out : Outcome) (m : Mutex.Machine) (s : Mutex.Table) (u : Mutex.Start) :=
  Offset.Alone.Safe m (.running (out.denial s u)) ∧ Offset.Alone.Safe m (.running (out.grant s u))

#print axioms AloneAt.after
#print axioms Trace.unique
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
