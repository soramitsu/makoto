import ValidatorBridgeOrder

/-! A work list for the named types used by E0910. A row lists the
    named types and specification calls found immediately at one type.
    Discovery pushes a type once. The pending list is top first. Calls
    are accumulated in an ordered set. No acyclicity is required. -/
namespace Makoto.S1.ValidatorBridge.Pending
open Visitor
set_option autoImplicit false
set_option maxHeartbeats 2400000

structure Row where
  types : List Nat := []
  calls : List Nat := []

def row (table : List Row) (i : Nat) : Row := table.getD i {}

def push (done stack : List Nat) : List Nat → List Nat
  | [] => stack
  | i::rest =>
    if i ∈ done ∨ i ∈ stack then push done stack rest
    else push done (i::stack) rest

private theorem pushed (done stack ids : List Nat) (j : Nat) :
    j ∈ push done stack ids ↔ j ∈ stack ∨ (j ∈ ids ∧ j ∉ done) := by
  induction ids generalizing stack with
  | nil => simp [push]
  | cons i rest ih =>
    rw [push]
    split
    · rename_i prior
      rw [ih,List.mem_cons]
      by_cases eq : j = i
      · subst j
        rcases prior with h|h <;> simp [h]
      simp [eq]
    · rename_i miss
      rw [ih,List.mem_cons,List.mem_cons]
      by_cases eq : j = i
      · subst j; simp [not_or.mp miss |>.1]
      simp [eq]

private def left (table : List Row) (done : List Nat) : Nat :=
  ((List.range table.length).filter fun i => !(done.contains i)).length

private theorem fewer (table : List Row) (done : List Nat) (i : Nat)
    (inside : i < table.length) (new : i ∉ done) : left table (i::done) < left table done := by
  have less (xs : List Nat) :
      (xs.filter fun n => !((i::done).contains n)).length +
        (if i ∈ xs then 1 else 0) ≤ (xs.filter fun n => !(done.contains n)).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases eq : i = x
      · subst x
        simp [new] at ih ⊢
        split at ih <;> omega
      · by_cases h : x ∈ done <;> simp [h,eq,Ne.symm eq] at ih ⊢ <;> omega
  simpa [left,List.mem_range,inside] using less (List.range table.length)

def scan (table : List Row) (done stack calls : List Nat) : Row :=
  match stack with
  | [] => ⟨done,calls⟩
  | i::rest =>
    if i ∈ done then scan table done rest calls
    else if i < table.length then
      let source := row table i
      scan table (i::done) (push (i::done) rest source.types) (collect calls source.calls)
    else scan table (i::done) rest calls
termination_by (left table done, stack.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (fewer _ _ _ (by assumption) (by assumption))
  · have eq : left table (i::done) = left table done := by
      unfold left
      congr 1
      apply List.filter_congr
      intro j mem
      have := List.mem_range.mp mem
      have : i ≠ j := by omega
      simp [Ne.symm this]
    rw [eq]
    exact Prod.Lex.right _ (by simp)

def close (table : List Row) (seed : Row) : Row :=
  scan table [] (push [] [] seed.types) (collect [] seed.calls)

/-- Independent least reachability relation. An invalid ID has no
    outgoing dependencies, matching the separate type check. -/
inductive Reached (table : List Row) (seed : Row) : Nat → Prop
  | root {i} (h : i ∈ seed.types) : Reached table seed i
  | next {i j} (prev : Reached table seed i) (h : j ∈ (row table i).types) : Reached table seed j

def Depends (table : List Row) (seed : Row) (j : Nat) : Prop :=
  j ∈ seed.calls ∨ ∃ i, Reached table seed i ∧ j ∈ (row table i).calls

variable {table : List Row} {seed : Row} {done stack calls : List Nat} {i j : Nat}

private theorem sound (visited : ∀ i ∈ done, Reached table seed i)
    (todo : ∀ i ∈ stack, Reached table seed i)
    (valid : ∀ j ∈ calls, Depends table seed j) (sorted : calls.Pairwise (· < ·)) :
    (∀ i ∈ (scan table done stack calls).types, Reached table seed i) ∧
    (∀ j ∈ (scan table done stack calls).calls, Depends table seed j) ∧
    (scan table done stack calls).calls.Pairwise (· < ·) := by
  induction done,stack,calls using scan.induct table with
  | case1 done calls =>
    rw [scan]
    exact ⟨visited,valid,sorted⟩
  | case2 done calls i rest old ih =>
    rw [scan,if_pos old]
    exact ih visited (fun _ h => todo _ (List.mem_cons_of_mem i h)) valid sorted
  | case3 done calls i rest new inside _ ih =>
    rw [scan,if_neg new,if_pos inside]
    have source := todo i (by simp)
    obtain ⟨order,added⟩ := keys calls (row table i).calls sorted
    refine ih ?_ ?_ ?_ order
    · intro j hit
      rcases List.mem_cons.mp hit with rfl|old
      · exact source
      exact visited _ old
    · intro j hit
      rcases (pushed _ _ _ _).mp hit with old|fresh
      · exact todo _ (List.mem_cons_of_mem i old)
      exact .next source fresh.1
    · intro j hit
      exact (added _).mp hit |>.elim (valid _) (fun h => .inr ⟨i,source,h⟩)
  | case4 done calls i rest new outside ih =>
    rw [scan,if_neg new,if_neg outside]
    refine ih ?_ (fun _ h => todo _ (List.mem_cons_of_mem i h)) valid sorted
    intro j hit
    rcases List.mem_cons.mp hit with rfl|old
    · exact todo _ (by simp)
    exact visited _ old

private def Covers (table : List Row) (done stack calls : List Nat) (finish : Row) : Prop :=
  (∀ j, j ∈ done ∨ j ∈ stack → j ∈ finish.types) ∧
  (∀ j ∈ calls, j ∈ finish.calls) ∧
  ∀ i ∈ finish.types, i ∉ done →
    (∀ j ∈ (row table i).types, j ∈ finish.types) ∧
    (∀ j ∈ (row table i).calls, j ∈ finish.calls)

private theorem complete (sorted : calls.Pairwise (· < ·)) :
    Covers table done stack calls (scan table done stack calls) := by
  induction done,stack,calls using scan.induct table with
  | case1 done calls =>
    rw [scan]
    exact ⟨fun _ hit => by simpa using hit,fun _ h => h,fun _ h ne => (ne h).elim⟩
  | case2 done calls i rest old ih =>
    rw [scan,if_pos old]
    obtain ⟨cover,keep,closed⟩ := ih sorted
    refine ⟨?_,keep,closed⟩
    intro j hit
    rcases hit with prior|inStack
    · exact cover _ (.inl prior)
    rcases List.mem_cons.mp inStack with rfl|rest
    · exact cover _ (.inl old)
    exact cover _ (.inr rest)
  | case3 done calls i rest new inside _ ih =>
    rw [scan,if_neg new,if_pos inside]
    obtain ⟨order,added⟩ := keys calls (row table i).calls sorted
    obtain ⟨cover,keep,closed⟩ := ih order
    refine ⟨?_,fun j h => keep j ((added j).mpr (.inl h)),?_⟩
    · intro j hit
      rcases hit with prior|inStack
      · exact cover j (.inl (List.mem_cons_of_mem _ prior))
      rcases List.mem_cons.mp inStack with rfl|rest
      · exact cover _ (.inl (by simp))
      exact cover _ (.inr ((pushed _ _ _ _).mpr (.inl rest)))
    · intro k seen fresh
      by_cases same : k = i
      · subst k
        refine ⟨?_,fun j h => keep j ((added j).mpr (.inr h))⟩
        intro j hit
        by_cases old : j ∈ i::done
        · exact cover j (.inl old)
        exact cover j (.inr ((pushed _ _ _ _).mpr (.inr ⟨hit,old⟩)))
      exact closed _ seen (by simp [same,fresh])
  | case4 done calls i rest new outside ih =>
    rw [scan,if_neg new,if_neg outside]
    obtain ⟨cover,keep,closed⟩ := ih sorted
    refine ⟨?_,keep,?_⟩
    · intro j hit
      apply cover
      simp only [List.mem_cons] at hit ⊢
      exact hit.elim (fun x => .inl (.inr x)) (fun h => h.elim (fun x => .inl (.inl x)) Or.inr)
    · intro k seen fresh
      by_cases same : k = i
      · subst k
        simp [row,List.getD,List.getElem?_eq_none (Nat.le_of_not_lt outside)]
      exact closed _ seen (by simp [same,fresh])

private theorem fromStart :
    (∀ i ∈ (close table seed).types, Reached table seed i) ∧
    (∀ j ∈ (close table seed).calls, Depends table seed j) ∧
    (close table seed).calls.Pairwise (· < ·) := by
  obtain ⟨sorted,mem⟩ := keys [] seed.calls (by simp)
  exact sound (by simp) (fun i h => .root (by simpa [pushed] using h))
    (fun j h => .inl (by simpa [mem] using h)) sorted

theorem reached_iff : i ∈ (close table seed).types ↔ Reached table seed i := by
  refine ⟨fromStart.1 i,?_⟩
  obtain ⟨cover,_,closed⟩ := complete (table := table) (done := []) (stack := push [] [] seed.types)
    (keys [] seed.calls (by simp)).1
  intro reached
  induction reached with
  | root h => exact cover _ (.inr (by simpa [pushed] using h))
  | next _ h ih => exact (closed _ ih (by simp)).1 _ h

theorem depends_iff : j ∈ (close table seed).calls ↔ Depends table seed j := by
  refine ⟨fromStart.2.1 j,?_⟩
  obtain ⟨sorted,mem⟩ := keys [] seed.calls (by simp)
  obtain ⟨_,keep,closed⟩ := complete (table := table) (done := []) (stack := push [] [] seed.types) sorted
  rintro (hit|⟨i,prev,hit⟩)
  · exact keep _ ((mem _).mpr (.inr hit))
  exact (closed i (reached_iff.mpr prev) (by simp)).2 _ hit

theorem ordered : (close table seed).calls.Pairwise (· < ·) := fromStart.2.2

#print axioms reached_iff
#print axioms depends_iff
#print axioms ordered
end Makoto.S1.ValidatorBridge.Pending
