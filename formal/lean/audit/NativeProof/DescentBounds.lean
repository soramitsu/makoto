import audit.NativeProof.Descent

namespace NativeProof.Descent

structure IndexedFact where
  relation : Relation
  left : Nat
  right : Nat

/-- A fact of the walk has a relation that `normalize` returns, and it holds. The scan
below relies on both. -/
def IndexedFact.valid (value : Nat → Int) (f : IndexedFact) :=
  kept f.relation ∧ holds f.relation (value f.left) (value f.right)

structure Bounds where
  lower : Option Int
  nonzero : Bool

def Bounds.valid (x : Int) (b : Bounds) :=
  (∀ n ∈ b.lower, n ≤ x) ∧ (b.nonzero = true → x ≠ 0)

def Bounds.record (b : Bounds) (n : Int) : Bounds :=
  { b with lower := some (match b.lower with | some old => max old n | none => n) }

theorem record_sound (x n : Int) (b : Bounds) (h : b.valid x) (hn : n ≤ x) :
    (b.record n).valid x := by
  rcases b with ⟨lo, nz⟩
  rcases h with ⟨bound, nonzero⟩
  constructor
  · intro v hv
    cases lo with
    | none =>
      simp [Bounds.record] at hv
      omega
    | some v' =>
      have := bound v' (by simp)
      simp [Bounds.record] at hv
      omega
  · exact nonzero

private def addKnown (op : Relation) (c : Int) (b : Bounds) : Bounds :=
  match boundAction op with
  | .weak => b.record c
  | .strict => b.record (min (2^127 - 1) (c + 1))
  | .nonzero => { b with nonzero := b.nonzero || c == 0 }

def Bounds.step (number : Nat → Option Int) (k : Nat) (b : Bounds) (f : IndexedFact) : Bounds := Id.run do
  let other ← if f.right == k then pure f.left
    else if f.left == k && (f.relation == .equal || f.relation == .unequal)
    then pure f.right else return b
  let some c := number other | return b
  return addKnown f.relation c b

private theorem addKnown_sound (op : Relation) (x c : Int) (b : Bounds)
    (hb : b.valid x) (stored : kept op) (row : holds op c x) : (addKnown op c b).valid x := by
  rcases kept_cases stored with rfl | rfl | rfl | rfl <;>
    simp only [holds, addKnown, boundAction] at *
  · exact record_sound _ _ _ hb row
  · exact record_sound _ _ _ hb (strict_bound _ _ _ row)
  · exact record_sound _ _ _ hb (by omega)
  · refine ⟨hb.1, ?_⟩
    intro h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | rfl
    · exact hb.2 h
    · omega

theorem step_sound (value : Nat → Int) (number : Nat → Option Int)
    (numbers : ∀ i v, number i = some v → value i = v)
    (k : Nat) (b : Bounds) (f : IndexedFact) (hb : b.valid (value k))
    (hf : f.valid value) : (b.step number k f).valid (value k) := by
  rcases f with ⟨op, l, r⟩
  obtain ⟨stored, hf⟩ := hf
  change kept op at stored
  change holds op (value l) (value r) at hf
  by_cases right : r = k
  · subst r
    cases hn : number l with
    | none => simpa [Bounds.step, hn] using hb
    | some n =>
      have h := addKnown_sound op (value k) n b hb stored (numbers l n hn ▸ hf)
      cases op <;> simpa [Bounds.step, hn, addKnown] using h
  · by_cases left : l = k
    · subst l
      cases hn : number r with
      | none => cases op <;> simpa [Bounds.step, right, hn] using hb
      | some n =>
        have eqn := numbers r n hn
        cases op <;> simp [Bounds.step, right, hn, addKnown, boundAction]
        all_goals first | exact hb | skip
        · exact record_sound _ _ _ hb (by simp [holds] at hf; omega)
        · apply addKnown_sound .unequal _ n b hb stored
          simp [holds] at *
          omega
    · cases op <;> simpa [Bounds.step, right, left] using hb

def Bounds.accepts (b : Bounds) (required : Int) : Prop :=
  ∃ v ∈ b.lower, required ≤ v ∨ (b.nonzero = true ∧ v = 0 ∧ required = 1)

/-- Every lower bound returned after scanning an arbitrary list of true facts is valid.
Length keys can start at zero and other keys start with no bound. -/
theorem scan_sound (value : Nat → Int) (number : Nat → Option Int)
    (numbers : ∀ i v, number i = some v → value i = v) (k : Nat) (start : Bounds)
    (facts : List IndexedFact) (required : Int)
    (initial : start.valid (value k)) (valid : ∀ f ∈ facts, f.valid value)
    (accepted : (facts.foldl (Bounds.step number k) start).accepts required) : required ≤ value k := by
  induction facts generalizing start with
  | nil =>
    obtain ⟨v, hv, hk | ⟨nz, rfl, rfl⟩⟩ := accepted
    · exact Int.le_trans hk (initial.1 v hv)
    · exact nonzero_bound _ (initial.1 _ hv) (initial.2 nz)
  | cons f fs ih =>
    apply ih _ (step_sound value number numbers k start f initial (valid _ (by simp)))
      (fun g hg => valid g (by simp [hg])) accepted

end NativeProof.Descent
