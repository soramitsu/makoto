import HostCellAllowance

/-! A larger initial step limit preserves an entire running raw trace,
    including pre-lock switches. Depth and the advice must stay fixed. -/
namespace Makoto.S1.Raw
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {b d : Budget} {a : Advice}
  {c t : Config C} {xs : List Advice}

private theorem sameAction (depth : b.depth = d.depth) (op : Op) :
    act cur b c op = act cur d c op := by
  cases op <;> try rfl
  simp only [act,depth]

theorem continuedStep (steps : b.steps ≤ d.steps) (depth : b.depth = d.depth)
    (ok : continuing (step cur p b a c).status = true) :
    step cur p d a c = step cur p b a c := by
  unfold step at ok ⊢
  cases top : c.live.stack with
  | nil => rfl
  | cons h k =>
    rw [top] at ok
    have more (good : ¬ c.ticks+1 > b.steps) : ¬ c.ticks+1 > d.steps := by omega
    cases h with
    | block x =>
      cases found : cur.fetch x with
      | none => simp only [dispatch,found,fetch]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [dispatch,found,fetch] at ok ⊢
        split at ok
        · rename_i wait
          rw [if_pos wait,if_pos wait]
        · rename_i stay
          rw [if_neg stay,if_neg stay]
          split at ok
          · contradiction
          · rename_i paid
            rw [if_neg (more paid),if_neg paid,sameAction depth]
    | loop l phase first =>
      cases phase <;> try rfl
      simp only [dispatch,phaseStep] at ok ⊢
      split at ok
      · contradiction
      · rename_i paid
        rw [if_neg (more paid),if_neg paid]

theorem continuedRun (steps : b.steps ≤ d.steps) (depth : b.depth = d.depth)
    (ok : run cur p b c xs = (.running,t)) : run cur p d c xs = (.running,t) := by
  induction xs generalizing c with
  | nil => exact ok
  | cons a xs ih =>
    rw [run] at ok ⊢
    split at ok
    · rename_i active
      rw [continuedStep steps depth active,if_pos active]
      exact ih ok
    · rename_i halt
      have eq := (Prod.mk.inj ok).1
      rw [eq] at halt
      contradiction

#print axioms continuedStep
#print axioms continuedRun
end Makoto.S1.Raw

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {header z : Start}
    {j : Post.Task} {stop final : Ctrl}

/-- Use a single budget from parent entry. Retain the independent
    rejection theorem for the original budget on exactly the same tape. -/
theorem Allowance.whole (h : Allowance p o s header z j stop final) :
    ∃ c xs, Raw.beginAt Raw.machine p 10 = some c ∧ tape p o s header = some (c,xs) ∧
      (xs ++ toLimit j ++ suffix j).length = fullCost j ∧
      (Raw.run Raw.machine p root.budget c (xs ++ toLimit j ++ suffix j)).1 = .abort .steps ∧
      ∀ b : Raw.Budget, 66 ≤ b.steps → b.depth = root.budget.depth →
        Raw.run Raw.machine p b c (xs ++ toLimit j ++ suffix j) = (.running,final) := by
  obtain ⟨c,xs,start,record,_,length,first,halt,last⟩ := h.actual
  refine ⟨c,xs,start,record,length,halt,fun b room depth => ?_⟩
  have lower : root.budget.steps ≤ b.steps := Nat.le_trans (by decide : root.budget.steps ≤ 66) room
  rw [Raw.splice,Raw.continuedRun lower depth.symm first]
  exact Raw.continuedRun (b := Post.longer) room depth.symm last

#print axioms Allowance.whole
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Fuel
