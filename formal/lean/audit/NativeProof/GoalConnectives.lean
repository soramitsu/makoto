import audit.NativeProof.GoalConnectiveSource

namespace NativeProof.GoalConnectives
open GoalConnectiveSource

private abbrev All (v : A → Prop) (xs : List (Form A)) := ∀ p ∈ xs, evaluate v p
private abbrev Any (v : A → Prop) (xs : List (Form A)) := ∃ p ∈ xs, evaluate v p

private theorem andFold (v : A → Prop) (xs : List (Form A)) (last : Form A) :
    evaluate v (xs.foldl (fun a t => .both t a) last) ↔ evaluate v last ∧ All v xs := by
  induction xs generalizing last with
  | nil => simp [All]
  | cons a xs ih => simp [List.foldl_cons,ih,evaluate,All,and_assoc,and_left_comm]

private theorem orFold (v : A → Prop) (xs : List (Form A)) (last : Form A) :
    evaluate v (xs.foldl (fun a t => .either t a) last) ↔ evaluate v last ∨ Any v xs := by
  induction xs generalizing last with
  | nil => simp [Any]
  | cons a xs ih =>
    simp [List.foldl_cons,ih,evaluate,Any,or_and_right,exists_or,or_assoc,or_left_comm]

theorem conjunction (v : A → Prop) (xs : List (Form A)) : evaluate v (conjKeep xs) ↔ All v xs := by
  unfold conjKeep grouped
  have rev : All v xs ↔ All v xs.reverse := by simp [All]
  rw [rev]
  cases xs.reverse <;> simp [evaluate,andFold,All]

theorem disjunction (v : A → Prop) (xs : List (Form A)) : evaluate v (disj xs) ↔ Any v xs := by
  unfold disj grouped
  have rev : Any v xs ↔ Any v xs.reverse := by simp [Any]
  rw [rev]
  cases xs.reverse <;> simp [evaluate,orFold,Any,or_and_right,exists_or]

theorem erased_conjunction (v : A → Prop) (xs : List (Form A)) : evaluate v (conj xs) ↔ All v xs := by
  rw [conj,conjunction]
  constructor
  · intro kept p member
    cases p <;> first | trivial | apply kept _ (List.mem_filter.mpr ⟨member,rfl⟩)
  · exact fun all p member => all p (List.mem_filter.mp member).1

private theorem impFold (v : A → Prop) (xs : List (Form A)) (last : Form A) :
    evaluate v (xs.foldl (fun a t => .guard t a) last) ↔ (All v xs → evaluate v last) := by
  induction xs generalizing last with
  | nil => simp [All]
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [evaluate,All,List.forall_mem_cons]
    exact ⟨fun h p => h p.2 p.1, fun h tail head => h ⟨head,tail⟩⟩

theorem implication (v : A → Prop) (gs : List (Form A)) (b : Form A) :
    evaluate v (chain gs b) ↔ (All v gs → evaluate v b) := by
  unfold chain
  split
  next h => cases b <;> simp [isTop,evaluate] at h ⊢
  next => exact (impFold v gs.reverse b).trans (by simp [All])

/-- The quantifier may erase its body syntactically. Every other branch tests
all its guards at the same bound value, including an empty carrier or guard list. -/
theorem guarded (v : D → A → Prop) (gs : List (Form A)) (b : Form A) :
    quantified v gs b ↔ ∀ x, All (v x) gs → evaluate (v x) b := by
  cases b <;> simp [quantified,isTop,evaluate,implication]

end NativeProof.GoalConnectives
