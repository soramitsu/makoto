import HostMixedPollingSnapshot

/-! Recover the five operations from EchoShared.check on the
    same loop used for polling. Their source spans are unrestricted. -/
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

def atOps (body : Raw.Block) (i : Nat) (ops : List EchoShared.Op) : Prop :=
  ∀ j op, ops[j]? = some op → ∃ stmt, body[i+j]? = some stmt ∧ EchoShared.instruction stmt = some op

theorem operations {ops : List EchoShared.Op}
    (seen : body.mapM EchoShared.instruction = some ops) :
    atOps body 0 ops := by
  intro j op hit
  simp only [Nat.zero_add]
  induction body generalizing ops j with
  | nil =>
    have eq : ops = [] := by simpa [eq_comm] using seen
    simp [eq] at hit
  | cons stmt stmts ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at seen
    obtain ⟨x,first,xs,rest,rfl⟩ := seen
    cases j with
    | zero =>
      have eq : x = op := Option.some.inj hit
      exact ⟨stmt,rfl,eq ▸ first⟩
    | succ j => exact ih rest j hit

structure Window (p : Schema.Program) (f : Func) (l : Raw.Loop) : Prop where
  entry : p.entry = some 10
  types : EchoShared.entryTypes f = true
  decl : EchoShared.declarations p = true
  ops : atOps l.body 10 EchoShared.launch

theorem window (layout : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (known : EchoShared.check p = true) : Window p f l := by
  obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp known
  have decl := (Bool.and_eq_true_iff.mp valid).2
  have extract := of_decide_eq_true checked
  simp only [EchoShared.extract,layout.fn,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq] at extract
  obtain ⟨_,entry,_,rfl,_,types,_,code,stmt,found,read⟩ := extract
  cases Option.some.inj (code.symm.trans layout.program)
  unfold Raw.Retry.listener at loop
  rw [found] at loop
  split at loop <;> try contradiction
  rename_i shape
  cases shape
  cases loop
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,_,_,seen,_,rfl⟩ := read
  refine ⟨entry,types,decl,?_⟩
  intro j op hit
  obtain ⟨stmt,pos,op⟩ := operations seen j op hit
  have lt : j < 5 := List.getElem?_eq_some_iff.mp hit |>.choose
  simp only [Nat.zero_add,List.getElem?_take,if_pos lt,List.getElem?_drop] at pos
  exact ⟨stmt,pos,op⟩

#print axioms operations
#print axioms window
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
