import HostMixedShutdownCloseEnter

/-! Copy the NetClose status at site 66 before entering the
    wait loop. Restore any auxiliary record from a refused launch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame} {flag : Bool}

namespace Shutdown.Close
open Listener.Positive (readyClose answerAt closedSlots waitSites active same reply Issued)
open Worker.Joint.Listener (save)
variable {limit : Listener.Positive.Limit} {block : Raw.Block} {g : Func} {t₀ : Mutex.Start}

def finish (v : Mutex.Start) (body block : Raw.Block) (limit : Listener.Positive.Limit) :=
  Mutex.movedTo (atCopy v body limit) (pollAt body block (v.ctrl.ticks+4))
    (saved (store v) (answerAt v limit))

theorem afterSave (live : Local p f s fd cap) (src : Verified p f body block)
    (signed : Raw.Data.inRange .I64 status = true) :
    Local p f (saved s status) fd cap :=
  write (write live (by decide : 44 ≤ 44) src.slot signed) (by decide : 44 ≤ 45) src.copy signed

theorem wait (base : Frame p f (fixedAt (atCopy v body limit)))
    (live : Local p f (store v) fd cap) (src : Verified p f body block)
    (paid : v.ctrl.ticks+4 ≤ b.steps) :
    steps b p f waitSites (atCopy v body limit) = some (finish v body block limit) ∧
      Frame p f (fixedAt (finish v body block limit)) ∧
      Local p f (store (finish v body block limit)) fd cap := by
  let a := fixedAt (atCopy v body limit)
  let x := answerAt v limit
  have signed : Raw.Data.inRange .I64 x = true := EchoParent.signed _ _
  have result := afterSave live src signed
  obtain ⟨loc,stmt⟩ := src.store
  have act := copied (v := a) base.caller live src x
  have run := Capacity.bind (a := a) (tail := []) (xs := [67,67,0,67]) base result stmt
    (by omega : v.ctrl.ticks+1 < b.steps) act
  have hit := run.trans (enter base result src.wait (by omega : v.ctrl.ticks+1+1+2 ≤ b.steps))
  exact ⟨carrySilent hit v.aux,
    ⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,rfl⟩,result⟩

theorem preserved (s : Store) (x : Int) (lo : i < 44) :
    (saved s x).locals[i]? = s.locals[i]? := by
  unfold saved closed
  rw [putOther (by omega : 45 ≠ i),putOther (by omega : 44 ≠ i)]

theorem answers (live : Local p f s fd cap) (src : Verified p f body block) (x : Int) :
    (saved s x).locals[44]? = some (number x .I64) ∧
    (saved s x).locals[45]? = some (number x .I64) := by
  have len := width live src
  simp [saved,closed,EchoReceive.put,len,show 44 < s.locals.length by omega]

#print axioms afterSave
#print axioms wait
#print axioms preserved
#print axioms answers
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
