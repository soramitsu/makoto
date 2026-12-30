import HostMixedPollingSlots

/-! Follow conditionals inside the listener loop, keeping the
    loop and enclosing windows. A completed arm pops at no cost. -/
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

def arm (body : Raw.Block) (i : Nat) (tail : Raw.Spine Raw.Window) (n : Nat)
    (inner : Raw.Block) :=
  cursor inner 0 (.block ⟨body,i+1⟩ :: tail) (n+1)

theorem branch (base : Frame p f a) (live : Empty p f s fd cap)
    (read : body[i]? = some ⟨.If (.Copy jSlot) arm1 arm2,k,loc⟩)
    (slot : s.locals[jSlot]? = some (bit value)) (paid : n < b.steps) :
    Listener.Positive.steps b p f (k::xs) (Mutex.movedTo a (cursor body i tail n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a
        (arm body i tail n (if value then arm1 else arm2)) s) := by
  refine Capacity.ordinary (mark := .enter) (ad := {condition := value})
    base live.toLocal read paid rfl rfl rfl (EchoParent.branchStep base.caller slot _ _) ?_
  have fetch : Raw.machine.fetch ⟨body,i⟩ =
      some (⟨.If (.Copy jSlot) arm1 arm2,k,loc⟩,⟨body,i+1⟩) := by
    simp [Raw.machine,Raw.advance,read]
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1 > b.steps by omega]
  cases value <;> rfl

theorem pop (base : Frame p f a) (live : Empty p f s fd cap)
    (read : inner[k]? = none) (b : Raw.Budget) (n : Nat) :
    Listener.Positive.steps b p f (0::xs)
      (Mutex.movedTo a (cursor inner k (.block ⟨body,i⟩ :: tail) n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a (cursor body i tail n) s) := by
  let v := Mutex.movedTo a (cursor inner k (.block ⟨body,i⟩ :: tail) n) s
  have fetch : Raw.machine.fetch ⟨inner,k⟩ = none := by simp [Raw.machine,Raw.advance,read]
  have typed : (Mutex.generic grant).shape p f v.data = true := (base.valid live.toLocal _).1
  have clear : vacant v.data = true := (base.valid live.toLocal _).2
  change Listener.Positive.steps b p f (0::xs) v = _
  have eq : v.ctrl = cursor inner k (.block ⟨body,i⟩ :: tail) n := rfl
  rw [Listener.Positive.steps]
  simp only [runPathAt,eq,cursor,HostReserve.VC.atTop,fetch,Raw.Full.place,Mutex.independent,
    spent,effectAt,Raw.step,Raw.dispatch,Raw.fetch,Raw.moving,typed,clear,
    Option.map_none,Option.getD_none,Option.isSome_none,Option.isNone_none,
    beq_self_eq_true,Bool.not_false,Bool.false_and,Bool.and_self,
    guard,ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  rfl

#print axioms branch
#print axioms pop
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
