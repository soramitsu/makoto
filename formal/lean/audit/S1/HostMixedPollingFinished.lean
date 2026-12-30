import HostMixedPollingBoundary

/-! Take the positive limit branch in the actual loop. The two
    writes record the comparison, and the next branch selects
    the break statement before a fresh socket request. -/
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
open EchoParent (onCode doneCode)
open EchoReceive (bitLive)
variable {s : Store} {total : Nat} {tail : Raw.Spine Raw.Window} {xs : List Nat}

namespace Count

def full (s : Store) (cap : Nat) := EchoReceive.put (tested s cap) 25 (bit true)

def done (s : Store) (cap : Nat) := EchoReceive.put (full s cap) 24 (bit true)

theorem finished (live : Count p f s fd cap total) (src : Script p f l mark) :
    Count p f (full s cap) fd cap total ∧ Count p f (done s cap) fd cap total ∧
      (done s cap).locals[24]? = some (bit true) := by
  have first := (next live src).1
  have second : Count p f (full s cap) fd cap total :=
    first.flag (by decide) (by decide) src.full true
  exact ⟨second,second.flag (by decide) (by decide) src.stop _,second.toClean.atSlot (by decide) _⟩

theorem bounded (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (met : 0 < cap ∧ cap ≤ total) (paid : n+4 ≤ b.steps) :
    Listener.Positive.steps b p f (33::34::35::36::0::xs) (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      Listener.Positive.steps b p f xs
        (Mutex.movedTo a (cursor l.body 2 tail (n+4)) (done s cap)) := by
  have first := (next live src).1
  obtain ⟨second,third,_⟩ := finished live src
  rw [choose base live src (by omega : n+2 ≤ b.steps),if_neg (Nat.ne_of_gt met.1)]
  have op : (onCode mark)[0]? =
      some ⟨.Let 25 (.Binary .Ge (.Copy 22) (.Copy 3)),35,mark.ge⟩ := rfl
  have copy : (onCode mark)[1]? = some ⟨.Let 24 (.Use (.Copy 25)),36,mark.copy⟩ := rfl
  have eval := EchoParent.geTest first.limit first.count
  rw [decide_eq_true (by omega : (cap : Int) ≤ (total : Int))] at eval
  have flag : (full s cap).locals[25]? = some (bit true) := first.toClean.atSlot (by decide) _
  refine (Capacity.bind base second.toLocal op (by omega : n+2 < b.steps)
    (EchoParent.bindStep base.caller first.toClean (by decide) eval (bitLive _))).trans ?_
  refine (Capacity.bind base third.toLocal copy (by omega : n+3 < b.steps)
    (EchoParent.useStep base.caller second.toClean (by decide) flag (bitLive _))).trans ?_
  exact pop base third (by rfl : (onCode mark)[2]? = none) b (n+4)

#print axioms finished
#print axioms bounded
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
