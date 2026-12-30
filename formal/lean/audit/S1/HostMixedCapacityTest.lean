import HostMixedCapacityControl

/-! Run the comparison and branch at sites 25 and 26. This
    chooses the original arm using the decoded capacity in slot 3,
    regardless of the parent clock on entry. -/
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

variable {fd : Int} {xs : List Nat}

def compared (s : Store) (cap : Nat) :=
  EchoReceive.put s 18 (bit (decide (cap = 0)))

def arm (z : SetupSpans) (cap : Nat) :=
  if cap = 0 then noWake z else wake z

def chosen (a : Mutex.Start) (body : Raw.Block) (z : SetupSpans) (n cap : Nat) :=
  Mutex.movedTo a (OptionStep.arm body 18 (n+2) (arm z cap) 0) (compared (store a) cap)

theorem Local.compared (live : Local p f s fd cap) (source : Layout p f body z) :
    Local p f (Capacity.compared s cap) fd cap :=
  live.write (by decide : 18 ≤ 18) (by decide) source.guardType (by cases decide (cap = 0) <;> rfl)
    (bitFree _)

theorem test (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (atTest : a.ctrl = OptionStep.frame body 17 n)
    (paid : n+2 ≤ b.steps) :
    steps b p f (25::26::xs) a = steps b p f xs (chosen a body z n cap) := by
  let t := compared (store a) cap
  have valid : Local p f t fd cap := live.compared source
  have compare : Raw.Full.compute (store a) (testZero .Eq) =
      .ok (bit (decide (cap = 0)),store a) := by
    simpa using EchoParent.zeroTest live.limit true
  have guardAt : t.locals[18]? = some (bit (decide (cap = 0))) :=
    live.toClean.atSlot (by decide) _
  obtain ⟨_,read⟩ := source.test
  obtain ⟨loc,choose⟩ := source.choose
  have initial : Mutex.movedTo a (cursor body 17 [] n) (store a) = a := by
    change Mutex.movedTo a (OptionStep.frame body 17 n) (store a) = a
    rw [← atTest]
    rfl
  refine Eq.trans (congrArg (steps b p f (25::26::xs)) initial.symm) ?_
  refine (bind base valid read (by omega : n < b.steps)
    (EchoParent.bindStep base.caller live.toClean (by decide) compare (bitLive _))).trans ?_
  refine ordinary (s := t) (mark := .enter) (ad := {condition := decide (cap = 0)})
    (c' := OptionStep.arm body 18 (n+2) (arm z cap) 0)
    base valid choose (by omega : n+1 < b.steps) rfl rfl rfl
    (EchoParent.branchStep base.caller guardAt _ _) ?_
  have fetch : Raw.machine.fetch ⟨body,18⟩ =
      some (⟨.If (.Copy 18) (noWake z) (wake z),26,loc⟩,⟨body,19⟩) := by
    simp [Raw.machine,Raw.advance,choose]
  change Raw.step _ _ _ _ (cursor body 18 [] (n+1)) = _
  simp only [Raw.step,cursor,Raw.dispatch,fetch,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,show ¬ n+1+1 > b.steps by omega]
  by_cases zero : cap = 0
  · rw [arm,if_pos zero,decide_eq_true zero]
    rfl
  rw [arm,if_neg zero,decide_eq_false zero]
  rfl

theorem selected (h : Context p req r x q addr cap) (ok : checked p = true)
    (positive : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (paid : (position r x q y).ticks+10+2 ≤ b.steps) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    ∃ z, Layout p r.parent (code r x q) z ∧
      steps b p r.parent [25,26] a = some (chosen a (code r x q) z a.ctrl.ticks cap) := by
  intro a
  obtain ⟨z,source⟩ := layout h ok
  obtain ⟨base,valid,_⟩ := start h source positive filled mk
  exact ⟨z,source,test (xs := []) base valid source rfl paid⟩

#print axioms Local.compared
#print axioms test
#print axioms selected
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
