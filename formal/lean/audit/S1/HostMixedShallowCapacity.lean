import HostMixedShallowConfigured

/-! Lower the parent at the allocation boundary. The call room
    changes, but the local state and both shared slots do not.
    Re-establish the capacity step on the smaller frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}
open FirstWrap.Counter
open FirstWrap.Counter.Capacity
open Listener.Configured (install openAt)
variable {m : Mutex.Machine}

theorem enter (h : Context p (tall req) r x q addr cap) (ok : Capacity.ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some j) (level : Nat) :
    let a := parentAt (startNode req r x q addr y) j (code r x q)
    ∃ l, Raw.Retry.listener (code r x q) = some l ∧
      let u := headerAt a (code r x q) l a.ctrl.ticks cap
      EchoParent.Poll (store u) (descriptor x addr) cap (waiter cap) 0 ∧
      Capacity.Entry p level a u cap := by
  intro a
  rw [Shallow.same two] at mk
  obtain ⟨z,l,source,loop⟩ := Capacity.inspected h ok
  obtain ⟨high,live,free⟩ := Capacity.start h source listener filled mk
  have base : Capacity.Frame p r.parent a :=
    ⟨⟨high.caller.fn,high.caller.active,high.caller.views⟩,high.saved,high.back,high.held⟩
  change Capacity.Local p r.parent (store a) (descriptor x addr) cap at live
  have atTest : a.ctrl = OptionStep.frame (code r x q) 17 a.ctrl.ticks := rfl
  have test := atDecision base live source atTest
  obtain ⟨top,miss⟩ := atHeader (level := level) (n := a.ctrl.ticks) base live source loop
  refine ⟨l,loop,(seededOK live source).1,test,top,miss,?_,?_⟩
  · change a.ctrl.ticks + Capacity.cost cap + 3 = _
    unfold Capacity.cost
    split <;> rfl
  by_cases off : cap = 0
  · subst cap
    rw [if_neg (fun b => b.2 rfl)]
    exact noWaiter live
  have id : a.ctrl.live.fid = 10 := rfl
  have idle : Constructor.current a = none := test.current
  split
  next late =>
    simp [openAt,idle,id,late.1,guard]
    exact Capacity.positive base live source atTest loop off h.frame.bound free level
  next early =>
    have small : ¬38 ≤ a.ctrl.ticks := fun x => early ⟨x,off⟩
    simp [openAt,small,guard]
    <;> rfl

#print axioms enter
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
