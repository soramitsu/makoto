import LocalOutput

/-!
Moving a line across a neighboring write to another file preserves all
five projections. It changes the completion order, even when the lines
have identical contents. Count all such adjacent positions, including
the optional slab header and the final cleanup transition.
-/
namespace NativeProof.LocalOutputSwap
open LocalOutputPlan (schedule)
open LocalOutputTrace (project check)
open LocalProcess (Files Run)

def changes (xs : List Nat) :=
  ((xs.zip xs.tail).filter (fun (x,y) => x != y)).length

private def tags := [65, 80, 82, 84, 76]

private theorem known (reuse : Bool) :
    ∀ d ∈ schedule reuse, d ∈ tags := by
  cases reuse <;> decide +kernel

theorem count (reuse : Bool) :
    changes (schedule reuse) = if reuse then 1005 else 1004 := by
  cases reuse <;> decide +kernel

private theorem commute (pre post : List Nat) {a b : Nat}
    (first : a % 256 ∈ tags) (second : b % 256 ∈ tags)
    (diff : a % 256 ≠ b % 256) :
    project (pre ++ b :: a :: post) = project (pre ++ a :: b :: post) := by
  simp only [project, List.foldr_append]
  congr 1
  simp only [List.foldr_cons]
  simp only [tags, List.mem_cons, List.not_mem_nil, or_false] at first second
  rcases first with h | h | h | h | h <;> rcases second with k | k | k | k | k <;>
    rw [h, k] at diff ⊢ <;> first | rfl | contradiction

theorem swap {pre post : List Nat} {a b : Nat} {f : Files} {r : Run}
    (seen : LocalOutput.Verified (pre ++ a :: b :: post) f r)
    (diff : a % 256 ≠ b % 256) :
    project (pre ++ b :: a :: post) = f ∧
    check (schedule r.base.isSome) (pre ++ b :: a :: post) f = false := by
  have inside : ∀ x ∈ pre ++ a :: b :: post, x % 256 ∈ tags := by
    intro x mem
    apply known r.base.isSome
    rw [← seen.order]
    exact List.mem_map_of_mem mem
  have first := inside a (by simp)
  have second := inside b (by simp)
  refine ⟨(commute pre post first second diff).trans seen.delivered, ?_⟩
  cases h : check (schedule r.base.isSome) (pre ++ b :: a :: post) f with
  | false => rfl
  | true =>
    have eq := List.append_cancel_left ((seen.only _).mp h)
    cases eq
    contradiction

theorem positions {js : List Nat} {f : Files} {r : Run} (seen : LocalOutput.Verified js f r) :
    changes (js.map (· % 256)) = if r.base.isSome then 1005 else 1004 := by
  rw [seen.order, count]

run_cmd do
  checkNativeProofAxioms ``count
  checkNativeProofAxioms ``swap
  checkNativeProofAxioms ``positions

end NativeProof.LocalOutputSwap
