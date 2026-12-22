import LoanMachineOverwrite

/-! For the three whole-array call sites the exclusive loan can be
represented by an empty caller slot while the callee is active. The
old value retained by the separation proof is inaccessible during the
call, and the restored result is equal as a full caller frame. This
reasoning applies to whole roots, not to partially borrowed fields. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open Sequence.Demo (rank atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 8000000

def suspend (s : Frame) := setSlot s 1 none

theorem inactive (s : Frame) : suspend s 1 = none ∧ ∀ i, i ≠ 1 → suspend s i = s i :=
  ⟨rfl,fun _ h => slot_frame _ _ h⟩

theorem whole_root (s out : Frame) (v : Value) (q : Mixed.Plan) (f : Nat)
    (loans : q.loans = [⟨f,⟨1,[]⟩,true,false⟩]) :
    Mixed.finish q (suspend s) out v = Mixed.finish q s out v := by
  have restored : restore out q.loans (suspend s) = restore out q.loans s := by
    rw [loans]
    cases seen : out f with
    | none => simp [restore,seen]
    | some x =>
      have replace : setSlot (suspend s) 1 (some x) = setSlot s 1 (some x) := by
        funext i
        by_cases eq : i = 1
        · subst i; rfl
        simp [setSlot,suspend,eq]
      simp only [restore,if_true,seen,bind,Option.bind_some]
      exact congrArg some replace
  simp only [Mixed.finish,restored]

def send (s : Frame) (q : Mixed.Plan) : Option (Frame × Frame) := do
  let (base,entry) ← Mixed.prepare s q
  return (suspend base,entry)

theorem empty {s saved entry : Frame} {q : Mixed.Plan}
    (stage : send s q = some (saved,entry)) : saved 1 = none := by
  obtain ⟨⟨_,_⟩,_,last⟩ := Option.bind_eq_some_iff.mp stage
  cases last
  rfl

def dispatchSuspended (g : Sequence.Graph) (order : Sequence.Orders) (q : Mixed.Plan)
    (s : Frame) : Option Frame := do
  let (base,entry) ← send s q
  let out ← Sequence.simulate (g.env rank) order (rank q.id+1) q.id entry
  Mixed.finish q base out .unit

def suspendedExit (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let g ← graph p
  let (_,afterLoop,_) ← sites p
  dispatchSuspended g order afterLoop s

def suspendedStep (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let g ← graph p
  let (plan,_,beforeSub) ← sites p
  let (base,entry) ← send s {plan with dst := none}
  let restored ← dispatchSuspended g order beforeSub entry
  let z ← decrement restored
  Mixed.finish plan base restored z

theorem dispatch_agrees (g : Sequence.Graph) (order : Sequence.Orders) (s : Frame) :
    dispatchSuspended g order dispatch s = unitCall g order dispatch s := by
  unfold dispatchSuspended unitCall send
  cases stage : Mixed.prepare s dispatch with
  | none => rfl
  | some pair =>
    obtain ⟨base,entry⟩ := pair
    simp only [bind,Option.bind_some,pure,whole_root _ _ _ dispatch 0 rfl]

variable {p : Schema.Program}

theorem exits (link : Corresponds p prog) (order : Sequence.Orders) (s : Frame) :
    suspendedExit p order s = runExit p order s := by
  simp only [suspendedExit,runExit,link.loans,link.calls,bind,Option.bind_some,dispatch_agrees]

theorem steps (link : Corresponds p prog) (order : Sequence.Orders) (s : Frame) :
    suspendedStep p order s = overwrite p order s := by
  simp only [suspendedStep,overwrite,link.loans,link.calls,bind,Option.bind_some,dispatch_agrees,send]
  cases stage : Mixed.prepare s {loopCall with dst := none} with
  | none => rfl
  | some pair =>
    obtain ⟨base,entry⟩ := pair
    simp only [Option.bind_some,pure,whole_root _ _ _ loopCall 1 rfl]

theorem physical (link : Corresponds p prog) (s : Frame) (x y u v : Row)
    {j : Int} (dom : 0 < j ∧ j ≤ 255) {order : Sequence.Orders} (ok : Sequence.Allowed order) :
    let saved := retained s j (rows x y u v)
    suspendedStep p order saved =
      some (setSlot (bindArray saved (written x y u v)) 5 (some (.num .u8 (j-1)))) :=
  (steps link _ _).trans (overwrites link dom _ _ _ _ _ ok)

theorem physical_exit (link : Corresponds p prog) (s : Frame) (x y u v : Row)
    {order : Sequence.Orders} (ok : Sequence.Allowed order) :
    let saved := bindArray s (rows x y u v)
    suspendedExit p order saved = some (bindArray saved (written x y u v)) :=
  (exits link _ _).trans ((uses_exit link _ _).trans (fired _ _ _ _ _ ok))

#print axioms whole_root
#print axioms empty
#print axioms steps
#print axioms exits
#print axioms physical
#print axioms physical_exit
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
