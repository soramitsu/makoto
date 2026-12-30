import DataRankedExtension

/-! All solutions are determined by their values at minus one
    when the negative step is injective on the allowable outputs.
    For Workspace this identifies every solution on both declarations,
    even when the input list is malformed. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Chain
set_option autoImplicit false

variable {α β : Type} {r : Rule α β} {f : α → Int → β}

theorem determinedBySeed (ok : Solves r f)
    (inside : ∀ s k, r.allowed (f s (.negSucc k)))
    (injective : ∀ s k x y, r.allowed x → r.allowed y →
      r.combine s (.negSucc k) x = r.combine s (.negSucc k) y → x = y) :
    f = solution r (fun s => f s (-1)) := by
  have start : ∀ s, r.allowed (f s (-1)) := by
    intro s; rw [show (-1 : Int) = Int.negSucc 0 by rfl]
    exact inside s 0
  have same := solves r (fun s => f s (-1)) start
  funext s i
  cases i with
  | ofNat n => exact forced ok s n
  | negSucc k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      have eq := ih
      rw [ok.2 s _ (by omega),same.2 s _ (by omega),r.fixed] at eq
      exact injective s k _ _ (inside s (k+1))
        (admissible r (fun s => f s (-1)) start s (k+1)) eq

#print axioms determinedBySeed
end Makoto.S1.Raw.Full.Goal.Ranked.Chain

namespace Makoto.S1.Raw.Full.Goal.Ranked.Workspace
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem classify {t : Total} (ok : Chain.Solves rule t) :
    (∀ xs, 0 ≤ t xs (-1) ∧ t xs (-1) < 256) ∧
      t = Chain.solution rule (fun xs => t xs (-1)) := by
  have bounded : ∀ xs k, rule.allowed (t xs (.negSucc k)) := by
    intro xs k
    rw [ok.2 xs _ (by omega)]
    exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  refine ⟨fun xs => bounded xs 0,Chain.determinedBySeed ok bounded ?_⟩
  intro xs k x y rx ry eq
  change 0 ≤ x ∧ x < 256 at rx
  change 0 ≤ y ∧ y < 256 at ry
  change step xs _ x = step xs _ y at eq
  unfold step plus at eq
  omega

variable {p : Program} {M : Meaning}

theorem complete (ok : WorkspaceModel.recognized p = true) :
    Follows p M ↔ ∃ seed : Row → Int, (∀ xs, 0 ≤ seed xs ∧ seed xs < 256) ∧
      ∀ i vs, i < 2 →
        @Meaning.value M i vs = interpret (Chain.solution rule seed) i vs ∧
        (@Meaning.truth M i vs ↔ (interpret (Chain.solution rule seed) i vs).yes) := by
  constructor
  · intro sat
    have eqs := (equations ok).mp sat
    obtain ⟨bounded,same⟩ := classify (recurrence eqs)
    refine ⟨_,bounded,?_⟩
    intro i vs bound
    rw [eqs.2.2 i vs bound]
    have agree : @Meaning.value M i vs =
        interpret (Chain.solution rule (fun xs => total M xs (-1))) i vs := by
      rw [← same]
      match i with
      | 0 => exact eqs.1 _
      | 1 => exact eqs.2.1 _
      | _+2 => omega
    exact ⟨agree,iff_of_eq (congrArg Image.yes agree)⟩
  · rintro ⟨seed,bounded,same⟩
    have sat := extendsSolution ok (Chain.solves rule seed bounded)
    have eqs := (equations ok).mp sat
    have totalEq : total M = total (model (Chain.solution rule seed)) := by
      funext xs i
      exact congrArg Image.num (same 1 (args xs i) (by decide)).1
    apply (equations ok).mpr
    refine ⟨fun vs => (same 0 vs (by decide)).1,fun vs => ?_,?_⟩
    · rw [totalEq]
      exact (same 1 vs (by decide)).1.trans (eqs.2.1 vs)
    · intro i vs bound
      rw [(same _ _ bound).1]
      exact (same _ _ bound).2

#print axioms classify
#print axioms complete
end Makoto.S1.Raw.Full.Goal.Ranked.Workspace
