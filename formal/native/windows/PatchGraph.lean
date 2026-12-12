import PatchSeek
import PatchFrame

namespace Windows

private theorem edge_patch (p : Image) (s : State) (cut value : Nat)
    (row : List Nat) (rest : List (List Nat)) (w : Write)
    (safe : safeCall p s cut = true) :
    diagnosticEdge p (patch cut value s) row rest w =
      (diagnosticEdge p s row rest w).map (patchFrame cut value) := by
  unfold diagnosticEdge
  rw [patch_call {p with scenario := writeCfg w} s cut value safe]
  cases e : external {p with scenario := writeCfg w} s .writeFile with
  | none => rfl
  | some r =>
    cases r with
    | inl => rfl
    | inr t =>
      simp only [Option.map_some, patchResult, patch]
      split <;> rfl

private theorem map_patch {α β : Type} (xs : List α) (f : α → Option β) (g : β → β) :
    xs.mapM (fun a => (f a).map g) = (xs.mapM f).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    cases f x <;> cases xs.mapM f <;> rfl

private theorem next_patch (p : Image) (live : List Nat) (cut value : Nat) (f : WriteFrame)
    (safe : retry p cut f.state 4096 = true) :
    diagnosticNext p live (patchFrame cut value f) =
      (diagnosticNext p live f).map (List.map (patchFrame cut value)) := by
  obtain ⟨t, reached, same, call⟩ := retry_sound p cut value _ _ safe
  simp only [diagnosticNext, patchFrame, reached, same]
  cases f.pending with
  | nil => rfl
  | cons row rest =>
    have edge : diagnosticEdge p (patch cut value t) row rest =
        fun w => (diagnosticEdge p t row rest w).map (patchFrame cut value) :=
      funext fun w => edge_patch p t cut value row rest w call
    dsimp only
    rw [edge, map_patch]
    simp only [patch, writeSize]
    split <;> split <;> rfl

-- Each row either reaches a retry using only the checked stack locations,
-- or exits with the right observation for every value of the saved words.
def Stable (p : Image) (live : List Nat) (cut : Nat) (f : WriteFrame) : Prop :=
  retry p cut f.state 4096 = true ∨
  ∀ value, diagnosticNext p live (patchFrame cut value f) = some []

def StableRange (p : Image) (live : List Nat) (cut : Nat) (get : Nat → WriteFrame)
    (start len : Nat) : Prop :=
  ∀ i, start ≤ i → i < start + len → Stable p live cut (get i)

theorem joinStable {p : Image} {live : List Nat} {cut : Nat} {get : Nat → WriteFrame}
    {start n m : Nat} (h : StableRange p live cut get start n)
    (k : StableRange p live cut get (start+n) m) : StableRange p live cut get start (n+m) := by
  intro i lo hi
  by_cases b : i < start+n
  · exact h i lo b
  · exact k i (by omega) (by omega)

theorem stableExit {p : Image} {live : List Nat} {cut : Nat} {get : Nat → WriteFrame} {i : Nat}
    (ok : ∀ value, diagnosticNext p live (patchFrame cut value (get i)) = some []) :
    StableRange p live cut get i 1 := by
  intro j lo hi
  have : j = i := by omega
  subst j
  exact .inr ok

theorem stableRetry {p : Image} {live : List Nat} {cut : Nat} {get : Nat → WriteFrame}
    {start len : Nat}
    (ok : (List.range' start len).all (fun i => retry p cut (get i).state 4096) = true) :
    StableRange p live cut get start len := by
  intro i lo hi
  exact .inl (List.all_eq_true.mp ok i (by simpa using And.intro lo hi))

theorem patch_covered {p : Image} {file : Option Image} {live : List Nat} {cut size : Nat}
    {get : Nat → WriteFrame} (link : file = some p)
    (closed : Covered file live get size 0 size)
    (stable : StableRange p live cut get 0 size) (value : Nat) :
    Covered file live (fun i => patchFrame cut value (get i)) size 0 size := by
  intro i lo hi
  subst file
  simp only [Option.bind_some]
  rcases stable i lo hi with safe | last
  · obtain ⟨cs, bounds, result⟩ := closed i lo hi
    change diagnosticNext p live (get i) = some _ at result
    refine ⟨cs, bounds, ?_⟩
    rw [next_patch p live cut value _ safe, result, Option.map_some, List.map_map]
    rfl
  · exact ⟨[], by simp, last value⟩

end Windows
