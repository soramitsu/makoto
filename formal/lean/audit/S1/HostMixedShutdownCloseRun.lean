import HostMixedShutdownCloseWait

/-! The close consumes the one host answer at site 65, retains
    it at slots 44 and 45, and reaches 68 four ticks later. -/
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

structure Reached (p : Schema.Program) (f : Func) (body : Raw.Block)
    (limit : Listener.Positive.Limit) (v w : Mutex.Start) : Prop where
  closed : closedSlots w limit (answerAt v limit) = true
  time : w.ctrl.ticks = v.ctrl.ticks+4
  aux : w.aux = v.aux
  base : Frame p f (fixedAt w)
  out : store w = saved (store v) (answerAt v limit)
  control : ∃ block, waiting body[24]? = some block ∧ w.ctrl = pollAt body block w.ctrl.ticks
  tape : w.data.host.tape = Machine.tail v.data.host.tape
  world : w.data.host.world =
    Host.charge (Worker.Joint.Listener.net limit.fd).call.op v.data.host.world

theorem slots (src : Verified p f body block) (live : Local p f (store v) fd cap)
    (held : Listener.Positive.same v limit = true) (base : Frame p f (fixedAt w))
    (after : Local p f (store w) fd cap)
    (out : store w = saved (store v) (answerAt v limit))
    (ctrl : w.ctrl = pollAt body block w.ctrl.ticks) :
    closedSlots w limit (answerAt v limit) = true := by
  have clear : vacant w.data = true := (base.valid after w.ctrl).2
  have calls : w.data.host.calls.live.fid = 10 := base.caller.active
  have empty : w.data.host.calls.saved = [] := base.saved
  have back : w.data.host.calls.live.back = [] := base.back
  have views : w.data.host.calls.live.views = [] := base.caller.views
  have on : Listener.Positive.active w = true := by
    unfold Listener.Positive.active
    rw [ctrl]
    simp [calls,empty,back,views,clear,pollAt,Capacity.cursor]
  have keep : Listener.Positive.same w limit = true := by
    unfold Listener.Positive.same
    rw [out,preserved _ _ (by decide : 3 < 44),preserved _ _ (by decide : 22 < 44),
      preserved _ _ (by decide : 5 < 44),preserved _ _ (by decide : 21 < 44)]
    exact held
  have locate : Raw.Full.place Raw.machine w.ctrl.live.stack = 68 := by
    obtain ⟨stmt,found,site⟩ := src.initial
    rw [ctrl]
    simp [pollAt,Capacity.cursor,Raw.Full.place,Raw.machine,Raw.advance,found,site]
  obtain ⟨at44,at45⟩ := answers live src (answerAt v limit)
  simp [closedSlots,on,keep,locate,out,at44,at45]

theorem run (layout : Layout p f body z) (ok : check p = true)
    (at65 : v.ctrl = Capacity.cursor body 22 [] v.ctrl.ticks)
    (ready : readyClose p f v limit = true) (signed : Raw.Data.inRange .I64 limit.fd = true)
    (live : Local p f (store v) fd cap) (paid : v.ctrl.ticks+4 ≤ b.steps) :
    ∃ t w, runPathAt b p f [65] v = some t ∧ steps b p f waitSites t = some w ∧
      Reached p f body limit v w ∧ Local p f (store w) fd cap := by
  obtain ⟨block,src⟩ := verified layout ok ready
  obtain ⟨call,base,_⟩ := run65 layout src at65 ready signed live (by omega : v.ctrl.ticks < b.steps)
  obtain ⟨hit,frame,result⟩ := wait base live src paid
  have held := (Listener.Positive.issuing layout.fn signed ready).kept
  exact ⟨_,_,call,hit,⟨slots src live held frame result rfl rfl,rfl,rfl,frame,rfl,
    ⟨_,src.wait,rfl⟩,rfl,rfl⟩,result⟩

theorem runCount (layout : Layout p f body z) (ok : check p = true)
    (at65 : v.ctrl = Capacity.cursor body 22 [] v.ctrl.ticks)
    (ready : readyClose p f v limit = true) (signed : Raw.Data.inRange .I64 limit.fd = true)
    (live : Count p f (store v) fd cap total) (paid : v.ctrl.ticks+4 ≤ b.steps) :
    ∃ t w, runPathAt b p f [65] v = some t ∧ steps b p f waitSites t = some w ∧
      Reached p f body limit v w ∧ Count p f (store w) fd cap total := by
  obtain ⟨t,w,call,hit,done,result⟩ := run layout ok at65 ready signed live.toLocal paid
  refine ⟨t,w,call,hit,done,result,?_,?_⟩
  · rw [done.out,preserved _ _ (by decide : 21 < 44),live.parent]
  · rw [done.out,preserved _ _ (by decide : 22 < 44),live.count]

#print axioms slots
#print axioms run
#print axioms runCount
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
