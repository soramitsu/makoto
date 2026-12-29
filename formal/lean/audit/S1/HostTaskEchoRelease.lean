import HostTaskEchoWitness

/-! Recover the option from the actual task frame at the clock cut.
    Resume the existing Result conversion in place. On a grant the
    checked detach consumes the right for the issued task. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

namespace Again

def selection (q : Start) : Option Post.Task :=
  match q.aux 37,q.aux 38 with
  | some (.variant 4 0 [.task 2]),none => some (some 2)
  | none,some (.record 3 []) => some none
  | _,_ => none

def release (p : Schema.Program) (q : Start) : Option (Post.Task × Start) := do
  let j ← selection q
  let t ← Post.extraPart p j q
  guard (Post.finished j t.ctrl && t.ctrl.ticks == 66)
  return (j,t)

theorem releasePath (up : Contains big Post.longer) (ok : release p q = some (j,u)) :
    Passage p big q.ctrl u.ctrl ∧ u.data = q.data ∧ u.ctrl.ticks = 66 ∧ Post.finished j u.ctrl = true := by
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,_,_,part,_,⟨finished,time⟩,rfl,rfl⟩ := ok
  simp only [Post.extraPart,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at part
  obtain ⟨_,_,c,ran,_,_,_,_,_,rfl⟩ := part
  refine ⟨?_,rfl,time,finished⟩
  exact (convertedPath (Post.traced ran) (by unfold Post.later;split <;> simp)).larger up

theorem picked (yes : Bool) (q : Start) (stop : Post.Config) :
    selection (Post.suspended q (Post.selected yes) stop) = some (Post.selected yes) := by
  cases yes <;> rfl

theorem released (yes : Bool) (start : Separate (Mutex.Accept.back q (Post.selected yes)))
    (held : (Mutex.Accept.back q (Post.selected yes)).aux 35 =
      some (HostSpawn.answer (Post.selected yes)))
    (other : ∀ i, i ≠ 35 → (Mutex.Accept.back q (Post.selected yes)).aux i = Mutex.Accept.fixed i)
    (ok : Post.validate p q (Post.selected yes) = some (stop,final)) (r : Mutex.Table) :
    let j := Post.selected yes
    let t := Post.continued q j final
    release p (Post.suspended q j stop) = some (j,t) ∧ Separate t ∧
      (∀ tag i, ¬ HostSpawn.permits (Post.released j) (.worker i tag)) ∧
      (r.resume 1 10 t).tasks.read 2 = r.tasks.read 2 := by
  obtain ⟨path,_,_,_,_,_,part,free,rights,worker⟩ := Post.parts r start held other ok
  refine ⟨?_,free,rights,worker⟩
  have stopHere := path.endpoint
  simp [release,picked,part,Post.continued,stopHere,path.endTicks,guard]

#print axioms releasePath
#print axioms picked
#print axioms released
end Again
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
