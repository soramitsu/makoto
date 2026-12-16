import audit.NativeProof.GroundValues

/-!
A finite edit map denotes a sequence with a constant background. The map
interface here is lookup, so no property of Rust's tree traversal is assumed.
The support bound and omission of entries equal to the fill are explicit.
-/
namespace NativeProof.SparseValues
open Makoto.Seq

structure Image where
  n : Nat
  fill : Int
  patch : Int → Option Int

def Image.cell (m : Image) (i : Int) : Int := (m.patch i).getD m.fill

def Represents (m : Image) (xs : List Int) : Prop :=
  len xs = m.n ∧ ∀ i, 0 ≤ i → i < (m.n : Int) → get xs i = m.cell i

structure Valid (m : Image) : Prop where
  large : 4096 ≤ m.n
  bounded : ∃ keys : List Nat, keys.length ≤ 64 ∧
    ∀ i v, m.patch i = some v → 0 ≤ i ∧ i < (m.n : Int) ∧ v ≠ m.fill ∧ i.toNat ∈ keys

theorem replicated (n : Nat) (v : Int) :
    Represents ⟨n, v, fun _ => none⟩ (List.replicate n v) := by
  refine ⟨len_replicate n v, ?_⟩
  intro i h₀ h
  rw [← GroundValues.repeated_read, if_pos ⟨h₀, h⟩]
  rfl

theorem read {m : Image} {xs : List Int} (r : Represents m xs) (i : Int) :
    get xs i = if 0 ≤ i ∧ i < (m.n : Int) then m.cell i else 0 := by
  split
  · next h => exact r.2 i h.1 h.2
  · next h =>
    by_cases neg : i < 0
    · exact get_of_neg xs neg
    · exact get_of_len_le xs (by rw [r.1]; omega)

def Image.write (m : Image) (i v : Int) : Image :=
  { m with patch := fun j =>
      if i = j ∧ 0 ≤ i ∧ i < (m.n : Int) then
        if v = m.fill then none else some v
      else m.patch j }

theorem write {m : Image} {xs : List Int} (r : Represents m xs) (i v : Int) :
    Represents (m.write i v) (update xs i v) := by
  refine ⟨(len_update xs i v).trans r.1, ?_⟩
  intro j h₀ h
  rw [get_update, r.1, r.2 j h₀ h]
  unfold Image.cell Image.write
  dsimp
  split
  · split <;> simp_all
  · rfl

def Image.clip (m : Image) (a b : Int) : Image :=
  let l := GroundValues.lo m.n a
  let u := GroundValues.hi m.n a b
  ⟨u - l, m.fill, fun i =>
    if 0 ≤ i ∧ i < ((u - l : Nat) : Int) then m.patch (l + i) else none⟩

theorem clip {m : Image} {xs : List Int} (r : Represents m xs) (a b : Int) :
    Represents (m.clip a b) (subrange xs a b) := by
  have size : xs.length = m.n := by have h := r.1; unfold len at h; omega
  let l := GroundValues.lo m.n a
  let u := GroundValues.hi m.n a b
  have lu : l ≤ u ∧ u ≤ m.n := by
    simp only [u, l, GroundValues.hi, GroundValues.lo]
    omega
  have same : subrange xs a b = subrange xs (l : Int) (u : Int) := by
    rw [← GroundValues.slice_correct xs a b]
    simp [GroundValues.slice, size, subrange, l, u]
  rw [same]
  constructor
  · rw [len_subrange xs (by omega) (by omega) (by rw [r.1]; omega)]
    change (u : Int) - l = ((u - l : Nat) : Int)
    omega
  · intro i h₀ h
    change i < ((u - l : Nat) : Int) at h
    rw [get_subrange xs (by omega) h₀ (by omega), r.2 _ (by omega) (by omega)]
    change (m.patch (l + i)).getD m.fill =
      (if 0 ≤ i ∧ i < ((u - l : Nat) : Int) then m.patch (l + i) else none).getD m.fill
    rw [if_pos ⟨h₀, h⟩]

/-- The support is an upper bound. At capacity a non-fill write must
replace an existing key. Restoring the fill never needs another slot. -/
theorem write_valid {m : Image} (large : 4096 ≤ m.n) (i v : Int)
    (keys : List Nat) (limit : keys.length ≤ 64)
    (support : ∀ j w, m.patch j = some w →
      0 ≤ j ∧ j < (m.n : Int) ∧ w ≠ m.fill ∧ j.toNat ∈ keys)
    (room : 0 ≤ i → i < (m.n : Int) → v ≠ m.fill →
      i.toNat ∈ keys ∨ keys.length < 64) : Valid (m.write i v) := by
  let more := if keys.length < 64 then i.toNat :: keys else keys
  refine ⟨large, more, ?_, ?_⟩
  · unfold more; split <;> simp_all <;> omega
  intro j w e
  change 0 ≤ j ∧ j < (m.n : Int) ∧ w ≠ m.fill ∧ j.toNat ∈ more
  simp only [Image.write] at e
  split at e
  · next hit =>
    obtain ⟨rfl, a, b⟩ := hit
    split at e
    · contradiction
    · next ne =>
      obtain rfl := Option.some.inj e
      refine ⟨a, b, ne, ?_⟩
      have h := room a b ne
      unfold more; split <;> simp_all
  · obtain ⟨a, b, ne, h⟩ := support j w e
    exact ⟨a, b, ne, by unfold more; split <;> simp_all⟩

theorem clip_valid {m : Image} (hm : Valid m) (a b : Int)
    (large : 4096 ≤ (m.clip a b).n) : Valid (m.clip a b) := by
  obtain ⟨keys, limit, support⟩ := hm.bounded
  let l := GroundValues.lo m.n a
  refine ⟨large, keys.map (fun k => k - l), by simpa using limit, ?_⟩
  intro i w h
  simp only [Image.clip] at h
  split at h
  · next inside =>
    obtain ⟨_, _, ne, key⟩ := support _ _ h
    refine ⟨inside.1, inside.2, ne, ?_⟩
    exact List.mem_map.mpr ⟨_, key, by unfold l; omega⟩
  · contradiction

private theorem fresh (n : Nat) (keys : List Nat) (room : keys.length < n) :
    ∃ i : Nat, i < n ∧ i ∉ keys := by
  induction n generalizing keys with
  | zero => omega
  | succ n ih =>
    by_cases h : n ∈ keys
    · obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp h
      obtain ⟨i, hi, free⟩ := ih (xs ++ ys) (by simp at room ⊢; omega)
      exact ⟨i, by omega, by simp at free ⊢; grind⟩
    · exact ⟨n, by omega, h⟩

theorem canonical {m p : Image} {xs ys : List Int}
    (hm : Valid m) (hp : Valid p) (r : Represents m xs) (s : Represents p ys) :
    xs = ys ↔ m = p := by
  constructor
  · rintro rfl
    obtain ⟨a, ha, left⟩ := hm.bounded
    obtain ⟨b, hb, right⟩ := hp.bounded
    have size : m.n = p.n := by have := r.1.symm.trans s.1; omega
    obtain ⟨k, hk, free⟩ := fresh m.n (a ++ b) (by
      rw [List.length_append]; have := hm.large; omega)
    simp only [List.mem_append, not_or] at free
    have l : m.patch k = none := by
      cases h : m.patch k with
      | none => rfl
      | some v => exact False.elim (free.1 (by simpa using (left _ _ h).2.2.2))
    have t : p.patch k = none := by
      cases h : p.patch k with
      | none => rfl
      | some v => exact False.elim (free.2 (by simpa using (right _ _ h).2.2.2))
    have fill : m.fill = p.fill := by
      have eq := (r.2 k (by omega) (by omega)).symm.trans (s.2 k (by omega) (by omega))
      simpa [Image.cell, l, t] using eq
    have edits : m.patch = p.patch := by
      funext i
      have eq := (read r i).symm.trans (read s i)
      cases x : m.patch i <;> cases y : p.patch i
      · rfl
      · obtain ⟨a₀, a₁, a₂, _⟩ := right _ _ y
        simp [Image.cell, size, a₀, a₁, x, y, fill] at eq
        exact False.elim (a₂ eq.symm)
      · obtain ⟨a₀, a₁, a₂, _⟩ := left _ _ x
        simp [Image.cell, ← size, a₀, a₁, x, y, ← fill] at eq
        exact False.elim (a₂ eq)
      · obtain ⟨a₀, a₁, _, _⟩ := left _ _ x
        simp [Image.cell, ← size, a₀, a₁, x, y] at eq
        exact congrArg some eq
    cases m; cases p; congr
  · rintro rfl
    apply Makoto.Seq.ext (r.1.trans s.1.symm)
    intro i _ _
    rw [read r, read s]

/-- A successful literal-bound check covers exactly the ordinary sequence guard. -/
theorem element_guard {m : Image} {xs : List Int} (hm : Valid m)
    (r : Represents m xs) (bound lo hi : Int) (size : bound = m.n) :
    (∀ i, 0 ≤ i → i < bound → lo ≤ get xs i ∧ get xs i ≤ hi) ↔
      (lo ≤ m.fill ∧ m.fill ≤ hi) ∧
        (∀ i v, m.patch i = some v → lo ≤ v ∧ v ≤ hi) := by
  subst bound
  constructor
  · intro ok
    obtain ⟨keys, small, support⟩ := hm.bounded
    obtain ⟨k, hk, free⟩ := fresh m.n keys (by have := hm.large; omega)
    constructor
    · have absent : m.patch k = none := by
        cases h : m.patch k with
        | none => rfl
        | some v => exact False.elim (free (by simpa using (support _ _ h).2.2.2))
      have h := ok k (by omega) (by omega)
      rw [r.2 _ (by omega) (by omega)] at h
      simpa [Image.cell, absent] using h
    · intro i v h
      obtain ⟨h₀,h₁,_,_⟩ := support i v h
      simpa [r.2 i h₀ h₁, Image.cell, h] using ok i h₀ h₁
  · rintro ⟨fill, patch⟩ i h₀ h₁
    rw [r.2 i h₀ h₁]
    unfold Image.cell
    cases h : m.patch i with
    | none => exact fill
    | some v => exact patch i v h

/-- The printed term folds updates over a replicate in map iteration order. -/
def emit (m : Image) (keys : List Int) : List Int :=
  keys.foldl (fun xs i => update xs i (m.cell i)) (List.replicate m.n m.fill)

private theorem replay (m : Image) (keys : List Int) (xs : List Int)
    (size : len xs = m.n) (j : Int) (h₀ : 0 ≤ j) (h : j < (m.n : Int)) :
    let ys := keys.foldl (fun zs i => update zs i (m.cell i)) xs
    len ys = m.n ∧ get ys j = if j ∈ keys then m.cell j else get xs j := by
  induction keys generalizing xs with
  | nil => simp [size]
  | cons i keys ih =>
    have step := ih (update xs i (m.cell i)) ((len_update _ _ _).trans size)
    simp only [List.foldl_cons, step.1, step.2, true_and, List.mem_cons, get_update, size]
    by_cases eq : i = j
    · subst i; simp [h₀, h]
    · simp [eq, Ne.symm eq]

theorem reified {m : Image} (keys : List Int) (hm : Valid m)
    (all : ∀ i v, m.patch i = some v → i ∈ keys) : Represents m (emit m keys) := by
  have run := replay m keys _ (len_replicate m.n m.fill)
  refine ⟨(run 0 (by omega) (by have := hm.large; omega)).1, ?_⟩
  intro j h₀ h
  unfold emit
  rw [(run j h₀ h).2]
  split
  · rfl
  · next absent =>
    rw [← GroundValues.repeated_read, if_pos ⟨h₀,h⟩]
    unfold Image.cell
    cases e : m.patch j with
    | none => rfl
    | some v => exact False.elim (absent (all j v e))

end NativeProof.SparseValues
