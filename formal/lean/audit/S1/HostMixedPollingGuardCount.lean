import HostMixedPollingLiveCount

/-! A zero limit or a strictly smaller live count takes the
    accepting branch. No first-iteration assumption is needed. -/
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

namespace Count
theorem guardPath (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (paid : n+shift cap ≤ b.steps) :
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
  rw [decide_eq_false (by omega : ¬ (cap : Int) ≤ (total : Int))] at eval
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

theorem beforeRead (base : Frame p f a) (live : Count p f s fd cap total) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (paid : n+shift cap+1 ≤ b.steps) :
    Listener.Positive.steps b p f (route cap ++ [38,0])
      (Mutex.movedTo a (cursor l.body 0 tail n) s) =
      some (Mutex.movedTo a (cursor l.body 3 tail (n+shift cap+1)) (checked s cap)) := by
  obtain ⟨_,_,valid,flag⟩ := next live src
  obtain ⟨_,test⟩ := src.skip
  rw [guardPath base live src openCap (by omega : n+shift cap ≤ b.steps)]
  rw [branch base valid test flag paid]
  exact pop (xs := []) base valid (by rfl : ([] : Raw.Block)[0]? = none) b (n+shift cap+1)

theorem toHost (base : Frame p f a) (live : Count p f s fd cap total)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (openCap : cap = 0 ∨ total < cap) (paid : n+due cap ≤ b.steps) (fresh : Bool) :
    Lead p b f (waiting cap) (Mutex.movedTo a (loopAt body l fresh n) s)
      (Mutex.movedTo a (cursor l.body 3 (spine body l) (n+due cap)) (checked s cap)) := by
  have ticks : n+due cap = n+1+shift cap+1 := by
    unfold due shift
    split <;> omega
  rw [ticks] at paid ⊢
  have first := start base live.toLocal loop src (by omega : n < b.steps) fresh
  refine first.append (Listener.Configured.Discovery.ordinary (beforeRead base live src openCap paid) ?_ ?_)
  · unfold route
    split <;> decide
  obtain ⟨loc,seen⟩ := src.call
  exact Listener.Configured.Discovery.inactive (i := 40) (by
    simp [Raw.Full.place,Mutex.movedTo,cursor,Raw.machine,Raw.advance,seen]) (by decide)


#print axioms guardPath
#print axioms beforeRead
#print axioms toHost
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
