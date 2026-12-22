import LoanMachineCombined

/-! A slot-level projection of the recognized combined Core. The call
plans and the entire borrowed graph are read again from the actual
program here. The scalar scheduler is the normalized private procedure
whose correspondence is required by the theorem. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open Sequence.Demo (atIndex rank)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 14000000

def unitCall (g : Sequence.Graph) (order : Sequence.Orders) (plan : Mixed.Plan)
    (s : Frame) : Option Frame := do
  let (base,entry) ← Mixed.prepare s plan
  let out ← Sequence.simulate (g.env rank) order (rank plan.id + 1) plan.id entry
  Mixed.finish plan base out .unit

def runStep (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let g ← graph p
  let (stepPlan,_,beforeSub) ← sites p
  let (base,entry) ← Mixed.prepare s stepPlan
  let restored ← unitCall g order beforeSub entry
  let z ← decrement restored
  Mixed.finish stepPlan base restored z

def runExit (p : Schema.Program) (order : Sequence.Orders) (s : Frame) : Option Frame := do
  let g ← graph p
  let (_,afterLoop,_) ← sites p
  unitCall g order afterLoop s

variable {p : Schema.Program} {n : Int} {x y u v : Row} {t : Bridge.State}
  {steps : Nat} {w : Frame}

theorem uses_step (link : Corresponds p prog) (order : Sequence.Orders) (s : Frame) :
    runStep p order s = call order s := by
  simp only [runStep,link.loans,link.calls,bind,Option.bind_some]
  rfl

theorem uses_exit (link : Corresponds p prog) (order : Sequence.Orders) (s : Frame) :
    runExit p order s = fire order s := by
  simp only [runExit,link.loans,link.calls,bind,Option.bind_some]
  rfl

structure Execution (p : Schema.Program) (n : Int) (x y u v : Row)
    (t : Bridge.State) (steps : Nat) (w : Frame) : Prop where
  link : Corresponds p prog
  result : Result n x y u v t steps w
  everyCall : ∀ m c b e o,
    Prefix prog (atIndex 1) Dispatch.route (start n x y u v) m c → Allowed o →
    step prog (atIndex 1) Dispatch.route o c = some (.pop e,b) →
    e.target = 6 ∧ ∃ j a, e.args = [j] ∧ (0 < j ∧ j ≤ 255) ∧ e.value = j - 1 ∧
      c.memory.current.frame 0 = some a ∧
      ∀ s order, Sequence.Allowed order →
        let saved := actual s j a
        runStep p order saved = some
          (setSlot (setSlot saved 1 (b.memory.current.frame 0)) 5 (some (.num .u8 e.value)))
  exit : ∃ r, w 0 = some r ∧ ∀ s order, Sequence.Allowed order →
    runExit p order (bindArray s r) =
      some (bindArray (bindArray s r) (written x y u v))

theorem execute (link : Corresponds p prog) (dom : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t steps w, Execution p n x y u v t steps w := by
  obtain ⟨t,steps,w,result⟩ := count_result n dom x y u v
  refine ⟨t,steps,w,link,result,?_,?_⟩
  · intro m c b e o path ok st
    obtain ⟨id,j,a,args,fit,answer,seen,site⟩ := result.stepCalls m c b e o path ok st
    refine ⟨id,j,a,args,fit,answer,seen,fun s order allowed => ?_⟩
    exact (uses_step link order (actual s j a)).trans (site s order allowed)
  · obtain ⟨r,seen,final⟩ := result.finalCall
    refine ⟨r,seen,fun s order allowed => ?_⟩
    rw [uses_exit link]
    exact final s order allowed

theorem single_core :
    (∃ p, Windows.CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, Windows.CoreBytes.Projected raw Schema.decode p →
      ∀ n, 0 ≤ n ∧ n ≤ 255 → ∀ x y u v,
        ∃ t steps w, Execution p n x y u v t steps w := by
  refine ⟨⟨merged,projected⟩,?_⟩
  intro p read n bounds
  cases projected.unique read
  exact execute linked bounds

#print axioms uses_step
#print axioms uses_exit
#print axioms execute
#print axioms single_core
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
