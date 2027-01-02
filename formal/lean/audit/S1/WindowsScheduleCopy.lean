import WindowsScheduleJoin

/-! The first three caller steps end with a yield. At step four the
    selected task either runs the worker or reserves its result.
    The Windows registry uses the issued key, which can differ from 2. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def orderedEvents (k : Nat) (r : JoinResults) (ids : List Nat) :
    List (Lifecycle.Windows.Event Raw.Full.Value × Lifecycle.Windows.Effect Raw.Full.Value) :=
  let reserve : Lifecycle.Windows.Change Raw.Full.Value := .update k (.reserve 1) .keep
  let finish := Lifecycle.Windows.Change.update k (.finish r.worker.value) .keep
  let copy := Lifecycle.Windows.Change.update k (.collect 1) (.copy 1 r.worker.value)
  let changes := if ids[3]? = some 2 then [finish,reserve,copy] else [reserve,finish,copy]
  changes.flatMap (actions k)

variable {past xs : Changes} {s t : Links.State Raw.Full.Value} {ids : List Nat} {r : JoinResults}

theorem orderedCopy (path : Links.Trace Links.start past s) (next : (Numbering.decode past).next = 2)
    (room : s.last + 1 < 2^64)
    (projection : xs.flatMap (actions (s.last + 1)) = orderedEvents (s.last + 1) r ids) :
    Links.checkJoin s 1 r.worker.value xs = some t ↔
      Links.Trace (Links.rollback s 1) (xs.flatMap (apart (s.last + 1))) t := by
  have aligned := Numbering.aligned path
  have key := Numbering.nextId aligned
  rw [next] at key
  have child := aligned.order 1 2 (by decide)
  rw [aligned.rootId,key] at child
  have order : Links.JoinOrder 1 r.worker.value (xs.flatMap (actions (s.last + 1))) := by
    rw [projection,orderedEvents]
    split
    · exact .inr (by simp [actions])
    · exact .inl (by simp [actions])
  rw [Links.checkedJoin (Links.reachable path).1]
  exact ⟨fun h => h.2.2.2,fun back => ⟨room,Nat.ne_of_gt child,order,back⟩⟩

variable {bs : List UInt8} {depth entry : Nat} {p : Schema.Program} {b : Raw.Budget}
    {args : List Raw.Full.Value} {input : Calls.Oracle} {sizes : Sizes}

theorem fourthDecision (ok : verifyYield bs depth b args input sizes = some (p,entry,r)) (k : Nat) :
    (turns r true)[3]? = some 2 ∧ (turns r false)[3]? = some 1 ∧
    turns r true ≠ turns r false ∧
    orderedEvents k r (turns r true) ≠ orderedEvents k r (turns r false) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,worker,_⟩ := yieldBody ok
  have positive : 0 < (workerTape r).length := (Typed.executes worker ⟨unit,unit,unit⟩ 0).1
  have early : (turns r true)[3]? = some 2 := by
    unfold turns
    cases h : (workerTape r).length with
    | zero => rw [h] at positive; contradiction
    | succ => rfl
  have late : (turns r false)[3]? = some 1 := rfl
  refine ⟨early,late,?_,?_⟩
  · intro eq
    rw [eq,late] at early
    contradiction
  · simp [orderedEvents,early,late,actions]

#print axioms orderedCopy
#print axioms fourthDecision
end Makoto.S1.Cooperative.Network.Typed.Fork
