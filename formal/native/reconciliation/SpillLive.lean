import DeferredPath
import SpillHandoff

/-!
The first two blocks move their literal into w21 before BL. The
remaining blocks compare with a fresh w8 and carry x21 through. The
closure never overwrites x22 through x28 in this part of the image.
-/
namespace NiuePay.A64.Deferred.Physical.Live
open NiuePay.Batch ColumnMemory ClosureFrame
open ClosureCalls (Call)

def count (c : Call) : Word := if c.site ≤ 33 then c.expected else 65535

/-- Independently thread the actual literals through the decoded list.
The equality with the pointwise count is checked in SpillImage. -/
def trace : Word → List Call → List Word
  | _, [] => []
  | prior, c :: tail =>
    let value := if c.site ≤ 33 then c.expected else prior
    value :: trace value tail

def args (x : Regs) (s : Setup) (c : Call) (lr : Word) : Regs := fun r =>
  if r = 21 then count c else if 22 ≤ r ∧ r ≤ 28 then x r else Path.args s c lr r

theorem passed (x : Regs) (s : Setup) (c : Call) (lr : Word) :
    args x s c lr 21 = count c ∧
    ∀ r, 22 ≤ r → r ≤ 28 → args x s c lr r = x r := by
  refine ⟨rfl, ?_⟩
  intro r lo hi
  rw [args, if_neg (by omega), if_pos ⟨lo, hi⟩]

def retained (y z : Regs) : Bool :=
  [21,22,23,24,25,26,27,28].all fun r => z r == y r

theorem restored (y : Regs) (slide : Word) (out : Outcome Totals) :
    retained y (Handoff.live y slide out) = true := by
  apply List.all_eq_true.mpr
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  apply beq_iff_eq.mpr
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem counterEq {z x : Regs} {s : Setup} {c : Call} {lr : Word}
    (saved : z 21 = args x s c lr 21) : Path.counter c z = c.expected := by
  rw [Path.counter, saved, (passed x s c lr).1, count]
  split <;> rfl

#print axioms passed
#print axioms restored
#print axioms counterEq
end NiuePay.A64.Deferred.Physical.Live
