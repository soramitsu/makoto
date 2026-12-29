import ValidatorBridge
import DataGoalLevel

/-! Completeness of the existing iterative level check. A ranking may use
    very large natural numbers. Count the vertices up to each rank to
    show that one round per function suffices, including disconnected
    components, empty bodies and targets outside the function table. -/
namespace Makoto.S1.ValidatorBridge
open Schema Raw.Full.Goal
set_option autoImplicit false
variable {p : Schema.Program} {rank : Nat → Nat} {i j : Nat} {js : List Nat}

private def width (p : Schema.Program) (rank : Nat → Nat) (i : Nat) : Nat :=
  ((List.range p.fns.length).filter fun x => rank x ≤ rank i).length

private theorem narrower (atI : i < p.fns.length) (lt : rank j < rank i) :
    width p rank j < width p rank i := by
  have smaller (xs : List Nat) :
      (xs.filter fun x => rank x ≤ rank j).length + (if i ∈ xs then 1 else 0) ≤
        (xs.filter fun x => rank x ≤ rank i).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases eq : i = x
      · subst x
        simp [Nat.not_le.mpr lt]
        split at ih <;> omega
      · by_cases a : rank x ≤ rank j
        · simp [a,eq,Nat.le_trans a (Nat.le_of_lt lt)]
          omega
        · by_cases b : rank x ≤ rank i <;> simp [eq,a,b] <;> omega
  simpa [width,atI] using smaller (List.range p.fns.length)

private theorem below (ord : Layered p rank) (row : (links p)[i]? = some js) (hit : j ∈ js) :
    rank j < rank i := by
  unfold links at row
  rw [List.getElem?_map,List.getElem?_zipIdx] at row
  cases fn : p.fns[i]? with
  | none => simp [fn] at row
  | some f =>
    cases run : f.body with
    | none => simp [fn,run] at row; subst js; contradiction
    | some code =>
      cases finite : f.mayDiverge with
      | true => simp [fn,run,finite] at row; subst js; contradiction
      | false =>
        simp [fn,run,finite] at row
        subst js
        obtain ⟨inside,ne⟩ := List.mem_filter.mp hit
        exact (ord i f code fn run finite j inside).resolve_left (by simpa using ne)

private def roundAt (p : Schema.Program) (n : Nat) : List Nat :=
  (List.range n).foldl (fun xs _ => Raw.Full.Goal.lift (links p) xs) []

private def highest (xs js : List Nat) (start : Nat) :=
  js.foldl (fun m j => max m (xs.getD j 0 + 1)) start

private theorem highest_eq (xs ys : List Nat)
    (agree : ∀ j ∈ js, xs.getD j 0 = ys.getD j 0) (start : Nat) :
    highest xs js start = highest ys js start := by
  induction js generalizing start with
  | nil => rfl
  | cons j js ih =>
    simp only [highest,List.foldl_cons,agree j (by simp)]
    exact ih (fun k h => agree _ (List.mem_cons_of_mem _ h)) _

private theorem bound (xs js : List Nat) (start : Nat) :
    start ≤ highest xs js start ∧ ∀ j ∈ js, xs.getD j 0 < highest xs js start := by
  induction js generalizing start with
  | nil => simp [highest]
  | cons j js ih =>
    obtain ⟨up,all⟩ := ih (max start (xs.getD j 0 + 1))
    change start ≤ highest xs js (max start (xs.getD j 0 + 1)) ∧
      ∀ k ∈ j::js, xs.getD k 0 < highest xs js (max start (xs.getD j 0 + 1))
    refine ⟨by omega,?_⟩
    intro k inside
    rcases List.mem_cons.mp inside with rfl|next
    · omega
    · exact all k next

private theorem nextRound (row : (links p)[i]? = some js) (n : Nat) :
    (roundAt p (n+1)).getD i 0 = highest (roundAt p n) js 0 := by
  simp [roundAt,List.range_succ,Raw.Full.Goal.lift,List.getD,row,highest]

private theorem absent (outside : ¬ i < p.fns.length) (n : Nat) :
    (roundAt p n).getD i 0 = 0 := by
  have row : (links p)[i]? = none := List.getElem?_eq_none (by simpa [links] using Nat.le_of_not_lt outside)
  cases n with
  | zero => rfl
  | succ n => simp [roundAt,List.range_succ,Raw.Full.Goal.lift,List.getD,row]

private theorem stable (ord : Layered p rank) (n : Nat)
    (enough : width p rank i ≤ n) :
    (roundAt p (n+1)).getD i 0 = (roundAt p n).getD i 0 := by
  induction n generalizing i with
  | zero =>
    by_cases inside : i < p.fns.length
    · have pos : 0 < width p rank i :=
        List.length_filter_pos_iff.mpr ⟨i,List.mem_range.mpr inside,by simp⟩
      omega
    · rw [absent inside,absent inside]
  | succ n ih =>
    by_cases inside : i < p.fns.length
    · have row := List.getElem?_eq_getElem (show i < (links p).length by simpa [links] using inside)
      rw [nextRound row,nextRound row n]
      apply highest_eq
      intro j hit
      have := narrower inside (below ord row hit)
      exact ih (by omega)
    · rw [absent inside,absent inside]

theorem complete (ord : Layered p rank) : layered p = true := by
  apply List.all_eq_true.mpr
  rintro ⟨js,i⟩ here
  apply List.all_eq_true.mpr
  intro j hit
  apply decide_eq_true
  have small : width p rank i ≤ p.fns.length := by
    simpa [width] using List.length_filter_le (fun x => decide (rank x ≤ rank i)) (List.range p.fns.length)
  have last := stable ord p.fns.length small
  rw [nextRound (List.mk_mem_zipIdx_iff_getElem?.mp here)] at last
  change (roundAt p p.fns.length).getD j 0 < (roundAt p p.fns.length).getD i 0
  rw [← last]
  exact (bound _ _ _).2 j hit

theorem layered_iff : layered p = true ↔ ∃ r, Layered p r :=
  ⟨fun ok => ⟨_,layeredSound ok⟩,fun ⟨_,ord⟩ => complete ord⟩

theorem accepted (ok : check p = true) : layered p = true := layered_iff.mpr (result ok)

#print axioms complete
#print axioms layered_iff
#print axioms accepted

end Makoto.S1.ValidatorBridge
