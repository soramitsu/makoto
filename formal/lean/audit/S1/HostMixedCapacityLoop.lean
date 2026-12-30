import HostMixedCapacitySeed
import HostTaskRetryEcho

/-! Recover the first listener loop from the same decoded body.
    Installing the loop frame consumes one tick. The loop's own
    first iteration has yet to run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

variable {fd : Int} {l : Raw.Loop} {xs : List Nat}

def ready (p : Schema.Program) :=
  checked p && ((p.fns[10]?.bind (·.body)).bind Raw.Retry.listener).isSome

theorem inspected (h : Context p req r x q addr cap) (ok : ready p = true) :
    ∃ z l, Layout p r.parent (code r x q) z ∧ Raw.Retry.listener (code r x q) = some l := by
  obtain ⟨check,hit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨z,source⟩ := layout h check
  simp only [source.fn,source.program,Option.bind_some,Option.isSome_iff_exists] at hit
  obtain ⟨l,loop⟩ := hit
  exact ⟨z,l,source,loop⟩

def top (body : Raw.Block) (l : Raw.Loop) (n : Nat) : Raw.Config Raw.Window :=
  ⟨⟨10,[.loop l .top true,.block ⟨body,22⟩],false,false⟩,[],n⟩

theorem enter (base : Frame p f a) (live : Local p f s fd cap)
    (loop : Raw.Retry.listener body = some l) (paid : n < b.steps) :
    steps b p f (32::xs) (Mutex.movedTo a (OptionStep.frame body 21 n) s) =
      steps b p f xs (Mutex.movedTo a (top body l (n+1)) s) := by
  unfold Raw.Retry.listener at loop
  split at loop <;> try contradiction
  rename_i block limit loc seen
  cases loop
  refine ordinary (mark := .loop) (ad := {}) (tail := []) (s := s)
    base live seen paid rfl rfl rfl ?_ ?_
  · simp only [EchoParent.action,Machine.perform,Machine.marked,Bool.false_eq_true,
      if_false,Machine.put,Calls.perform,base.caller.active,base.caller.fn,must,
      Bind.bind,Except.bind,base.caller.views,Calls.inside,Raw.Full.perform]
    rfl
  have fetch : Raw.machine.fetch ⟨body,21⟩ =
      some (⟨.While [] (.Const (.Bool true)) [] [] block limit,32,loc⟩,⟨body,22⟩) := by
    simp [Raw.machine,Raw.advance,seen]
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  rfl

def headerAt (a : Mutex.Start) (body : Raw.Block) (l : Raw.Loop) (n cap : Nat) :=
  Mutex.movedTo a (top body l (n+cost cap+3)) (seeded (store a) cap)

theorem loopEntry (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (loop : Raw.Retry.listener body = some l)
    (paid : n+cost cap+3 ≤ b.steps) :
    steps b p f (30::31::32::xs) (joined a body n cap) =
      steps b p f xs (headerAt a body l n cap) :=
  (seed (xs := 32::xs) base live source (by omega : n+cost cap+2 ≤ b.steps)).trans
    (enter base (typedSeed live source).2 loop paid)

#print axioms inspected
#print axioms enter
#print axioms loopEntry
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
