import HostMixedShutdownCloseStore

/-! Run NetClose at site 65. Only the close reply is consumed,
    with the concrete world, cursor, stock and auxiliary frame. -/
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

def atCopy (v : Mutex.Start) (body : Raw.Block) (limit : Listener.Positive.Limit) : Mutex.Start :=
  ⟨Capacity.cursor body 23 [] (v.ctrl.ticks+1),Listener.Positive.reply v limit,v.aux⟩

theorem fixedFrame (fn : p.fns[10]? = some f) (active : Listener.Positive.active v = true) :
    Frame p f (fixedAt v) := by
  simp only [Listener.Positive.active,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at active
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,id⟩,_⟩,saved⟩,views⟩,back⟩,_⟩,_⟩,_⟩ := active
  exact ⟨⟨fn,id,views⟩,saved,back,rfl⟩

theorem run65 (layout : Layout p f body z) (src : Verified p f body block)
    (at65 : v.ctrl = Capacity.cursor body 22 [] v.ctrl.ticks)
    (ready : readyClose p f v limit = true) (signed : Raw.Data.inRange .I64 limit.fd = true)
    (live : Local p f (store v) fd cap) (paid : v.ctrl.ticks < b.steps) :
    let t := atCopy v body limit
    runPathAt b p f [65] v = some t ∧ Frame p f (fixedAt t) ∧
      Local p f (store t) fd cap := by
  intro t
  have issued := Listener.Positive.issuing layout.fn signed ready
  have base := fixedFrame layout.fn issued.active
  have ret : Local p f (store t) fd cap :=
    write live (by decide : 44 ≤ 44) src.slot (EchoParent.signed _ _)
  have frame : Frame p f (fixedAt t) :=
    ⟨⟨base.caller.fn,base.caller.active,base.caller.views⟩,base.saved,base.back,rfl⟩
  refine ⟨?_,frame,ret⟩
  obtain ⟨loc,read⟩ := src.close
  obtain ⟨g,idx,foreignBody⟩ := src.leaf
  simp only [readyClose,Bool.and_eq_true,Bool.not_eq_true'] at ready
  have plain := ready.1.2
  have heap := ready.2
  have fetch : Raw.machine.fetch ⟨body,22⟩ =
      some (⟨Worker.Joint.Listener.close,65,loc⟩,⟨body,23⟩) := by
    simp [Raw.machine,Raw.advance,read]
  have here : Raw.Full.place Raw.machine v.ctrl.live.stack = 65 ∧
      Mutex.independent p v.ctrl.live.stack = true ∧ spent Raw.machine b v.ctrl = false := by
    rw [at65]
    simp [Capacity.cursor,Raw.Full.place,Mutex.independent,spent,fetch,paid,plain,heap]
  have ran : Raw.step Raw.machine p b {} v.ctrl = ⟨.next,.running,t.ctrl⟩ := by
    rw [at65]
    simp only [Raw.step,Capacity.cursor,Raw.dispatch,fetch,Raw.fetch,Worker.Joint.Listener.close,
      Raw.locking,Bool.false_and,Bool.false_eq_true,ite_false,show ¬ v.ctrl.ticks+1 > b.steps by omega,
      Raw.plan,Raw.invoke,idx,foreignBody]
    rfl
  have shape : (Mutex.generic grant).shape p f t.data = true := (frame.valid ret t.ctrl).1
  have clear : vacant t.data = true := (frame.valid ret t.ctrl).2
  have did : effectAt Raw.machine (Mutex.generic grant) p f v.data v.ctrl.live.stack =
      .ok ⟨t.data,{},none⟩ := issued.effect grant
  have unchanged : t.data.next = v.data.next ∧ t.data.stock = v.data.stock := ⟨rfl,rfl⟩
  simp only [runPathAt,here.1,here.2.1,here.2.2,did,shape,ran,clear,unchanged.1,unchanged.2,
    beq_self_eq_true,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some,Option.isNone_none]
  rfl

#print axioms fixedFrame
#print axioms run65
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
