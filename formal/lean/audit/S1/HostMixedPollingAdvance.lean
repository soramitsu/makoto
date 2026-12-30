import HostMixedPollingWindow

/-! Run the five launch sites with the actual budget. Only
    the active cursor changes as the parent approaches the fork. -/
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

variable {op : EchoShared.Op} {ops : List EchoShared.Op}
open Listener.Configured.Reply (linear)

def startOp (v : Mutex.Start) (body : Raw.Block) (l : Raw.Loop) (i n : Nat) :=
  {v with ctrl := Capacity.cursor l.body i (spine body l) n}

theorem advanceOp (h : Snapshot p f body l fd cap v status) (known : Window p f l)
    (site : ∃ stmt, l.body[i]? = some stmt ∧ EchoShared.instruction stmt = some op)
    (flat : linear p op = true) (paid : n < b.steps) :
    CellStep.advance p b (startOp v body l i n) op =
      some (Capacity.cursor l.body (i+1) (spine body l) (n+1)) := by
  obtain ⟨stmt,lookup,read⟩ := site
  have fetch : Raw.machine.fetch ⟨l.body,i⟩ = some (stmt,⟨l.body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,lookup]
  let c := Capacity.cursor l.body i (spine body l) n
  have top : c.live.stack = .block ⟨l.body,i⟩ :: spine body l := rfl
  have cost : c.ticks < b.steps := paid
  have ran : Raw.step Raw.machine p b {} c =
      ⟨.next,.running,Capacity.cursor l.body (i+1) (spine body l) (n+1)⟩ := by
    rw [Static.fetched' top fetch cost rfl,Listener.Configured.Reply.next read flat]
    rfl
  have pass : spent Raw.machine b c = false := by simp [spent,top,fetch,cost]
  have ctrl : (startOp v body l i n).ctrl = c := rfl
  have tag : c.live.fid = 10 := rfl
  have saved : c.saved = [] := rfl
  have idle : c.live.unlock = false := rfl
  have data : (startOp v body l i n).data = v.data := rfl
  have same : store (startOp v body l i n) = store v := rfl
  simp only [CellStep.advance,h.frame.caller.fn,known.entry,known.types,known.decl,
    ctrl,tag,saved,idle,top,fetch,pass,ran,data,same,h.frame.caller.active,h.frame.caller.views,
    h.frame.saved,h.frame.back,h.live.tickets,h.data.1,read,beq_self_eq_true,
    List.isEmpty_nil,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]

#print axioms advanceOp
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
