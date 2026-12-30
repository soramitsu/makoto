import HostMixedPollingBranch

/-! Compute the dispatch condition from the live count and
    limit. With no prior accept, either arm reaches site 38
    with a false exit flag, even after repeated read errors. -/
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

def tested (s : Store) (cap : Nat) := EchoReceive.put s 23 (bit (decide (cap ≠ 0)))

def selected (s : Store) (cap : Nat) :=
  if cap = 0 then tested s cap else EchoReceive.put (tested s cap) 25 (bit false)

def checked (s : Store) (cap : Nat) := EchoReceive.put (selected s cap) 24 (bit false)

def shift (cap : Nat) := if cap = 0 then 3 else 4

def route (cap : Nat) : List Nat :=
  if cap = 0 then [33,34,37,0] else [33,34,35,36,0]

theorem next (live : Empty p f s fd cap) (src : Script p f l mark) :
    Empty p f (tested s cap) fd cap ∧ Empty p f (selected s cap) fd cap ∧
    Empty p f (checked s cap) fd cap ∧ (checked s cap).locals[24]? = some (bit false) := by
  have first : Empty p f (tested s cap) fd cap :=
    live.flag (by decide) (by decide) src.bounded _
  have second : Empty p f (selected s cap) fd cap := by
    unfold selected
    split
    · exact first
    exact first.flag (by decide) (by decide) src.full _
  exact ⟨first,second,second.flag (by decide) (by decide) src.stop _,
    second.toClean.atSlot (by decide) _⟩

theorem choose (base : Frame p f a) (live : Empty p f s fd cap) (src : Script p f l mark)
    (paid : n+2 ≤ b.steps) :
    Listener.Positive.steps b p f (33::34::xs) (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      Listener.Positive.steps b p f xs (Mutex.movedTo a
        (arm l.body 1 tail (n+1) (if cap = 0 then offCode mark else onCode mark))
        (tested s cap)) := by
  obtain ⟨_,read⟩ := src.test
  obtain ⟨_,fork⟩ := src.choice
  have first := (next live src).1
  have eval : Raw.Full.compute s (testZero .Ne) =
      .ok (bit (decide (cap ≠ 0)),s) := by simpa using EchoParent.zeroTest live.limit false
  have slot : (tested s cap).locals[23]? = some (bit (decide (cap ≠ 0))) :=
    live.toClean.atSlot (by decide) _
  refine (Capacity.bind base first.toLocal read (by omega : n < b.steps)
    (EchoParent.bindStep base.caller live.toClean (by decide) eval (bitLive _))).trans ?_
  refine (branch (xs := xs) (tail := tail) base first fork slot
    (by omega : n+1 < b.steps)).trans ?_
  by_cases zero : cap = 0 <;> simp [zero]

theorem guardPath (base : Frame p f a) (live : Empty p f s fd cap) (src : Script p f l mark)
    (paid : n+shift cap ≤ b.steps) :
    Listener.Positive.steps b p f (route cap ++ xs) (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      Listener.Positive.steps b p f xs
        (Mutex.movedTo a (cursor l.body 2 tail (n+shift cap)) (checked s cap)) := by
  obtain ⟨first,second,third,_⟩ := next live src
  by_cases zero : cap = 0
  · simp only [route,shift,if_pos zero,List.cons_append,List.nil_append] at paid ⊢
    rw [choose base live src (by omega : n+2 ≤ b.steps),if_pos zero]
    have op : (offCode mark)[0]? =
        some ⟨.Let 24 (.Use (.Const (.Bool false))),37,mark.off⟩ := rfl
    have eval : Raw.Full.compute (tested s cap) (.Use (.Const (.Bool false))) =
        .ok (bit false,tested s cap) := rfl
    have valid := first.flag (by decide) (by decide) src.stop false
    refine (Capacity.bind base valid.toLocal op (by omega : n+2 < b.steps)
      (EchoParent.bindStep base.caller first.toClean (by decide) eval (bitLive _))).trans ?_
    rw [checked,selected,if_pos zero]
    exact pop base valid (by rfl : (offCode mark)[1]? = none) b (n+3)
  simp only [route,shift,if_neg zero,List.cons_append,List.nil_append] at paid ⊢
  rw [choose base live src (by omega : n+2 ≤ b.steps),if_neg zero]
  have op : (onCode mark)[0]? =
      some ⟨.Let 25 (.Binary .Ge (.Copy 22) (.Copy 3)),35,mark.ge⟩ := rfl
  have copy : (onCode mark)[1]? = some ⟨.Let 24 (.Use (.Copy 25)),36,mark.copy⟩ := rfl
  have eval := EchoParent.geTest first.limit first.count
  rw [decide_eq_false (by omega : ¬ (cap : Int) ≤ 0)] at eval
  have flag : (selected s cap).locals[25]? = some (bit false) := by
    rw [selected,if_neg zero]
    exact first.toClean.atSlot (by decide) _
  have valid := first.flag (by decide) (by decide) src.full false
  refine (Capacity.bind base valid.toLocal op (by omega : n+2 < b.steps)
    (EchoParent.bindStep base.caller first.toClean (by decide) eval (bitLive _))).trans ?_
  rw [← show selected s cap = EchoReceive.put (tested s cap) 25 (bit false) by
    rw [selected,if_neg zero]]
  refine (Capacity.bind base third.toLocal copy (by omega : n+3 < b.steps)
    (EchoParent.useStep base.caller second.toClean (by decide) flag (bitLive _))).trans ?_
  exact pop base third (by rfl : (onCode mark)[2]? = none) b (n+4)

#print axioms next
#print axioms choose
#print axioms guardPath
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
