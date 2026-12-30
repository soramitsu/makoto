import HostMixedPollingIssueCount

/-! Follow the actual five operations with the auxiliary record
    and every live scalar, preserving them through the spawn. -/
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

namespace WaitingFork

variable {op : EchoShared.Op} {ops : List EchoShared.Op}
open Listener.Configured.Reply (linear)

theorem advanceOp (h : WaitingFork p f body l fd cap total v status) (known : Window p f l)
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
  simp only [CellStep.advance,h.actual.caller.fn,known.entry,known.types,known.decl,
    ctrl,tag,saved,idle,top,fetch,pass,ran,data,same,h.actual.caller.active,h.actual.caller.views,
    h.actual.saved,h.actual.back,h.live.tickets,h.data.1,read,beq_self_eq_true,
    List.isEmpty_nil,Bool.not_false,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def]

theorem subroute (h : WaitingFork p f body l fd cap total v status) (known : Window p f l)
    (read : atOps l.body i ops) (flat : ops.all (linear p) = true)
    (paid : n+ops.length ≤ b.steps) :
    Mutex.Accept.route p b (startOp v body l i n) ops =
      some (startOp v body l (i+ops.length) (n+ops.length)) := by
  induction ops generalizing i n with
  | nil => rfl
  | cons op ops ih =>
    rw [List.all_cons] at flat
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp flat
    rw [List.length_cons] at paid
    have step := advanceOp (i := i) h known (read 0 op rfl) first (by omega : n < b.steps)
    have rest : atOps l.body (i+1) ops := by
      intro j other hit
      rw [show i+1+j = i+(j+1) by omega]
      exact read (j+1) other hit
    rw [Mutex.Accept.route,step]
    have next := ih rest later (by omega : n+1+ops.length ≤ b.steps)
    rw [List.length_cons,show i+(ops.length+1) = i+1+ops.length by omega,
      show n+(ops.length+1) = n+1+ops.length by omega]
    exact next

theorem executed (h : WaitingFork p f body l fd cap total v status)
    (known : Window p f l) (ok : Listener.Configured.Reply.checked p = true)
    (paid : v.ctrl.ticks+5 ≤ b.steps) :
    Mutex.Accept.route p b v EchoShared.launch = some (offeredAt v body l) := by
  have same : startOp v body l 10 v.ctrl.ticks = v := by
    unfold startOp
    rw [← h.ctrl]
  have ran := subroute (n := v.ctrl.ticks) h known known.ops (Bool.and_eq_true_iff.mp ok).2 paid
  rw [same] at ran
  exact ran


#print axioms advanceOp
#print axioms subroute
#print axioms executed
end WaitingFork
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
