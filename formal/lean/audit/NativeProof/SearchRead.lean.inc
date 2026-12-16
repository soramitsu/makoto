import ReadReserve

namespace NativeProof.SearchRead

open GetAllocation ReadReserve

abbrev Chain := List (Bytes × Bytes)
abbrev Buckets := Fin 4 → Chain

def step (h : Fin 4) (x : Int) : Fin 4 := Fin.ofNat 4 (h.val * 3 + x.toNat)
def bucket (key : Bytes) : Fin 4 := key.foldl step 0

-- The product and the sum fit in usize before the reduction.
theorem hashStep (h : Fin 4) (x : Int) (byte : 0 ≤ x ∧ x ≤ 255) :
    ((step h x).val : Int) = (h.val * 3 + x) % 4 ∧ h.val * 3 + x.toNat ≤ 264 := by
  simp only [step, Fin.val_ofNat]
  omega

theorem polynomial (key : Bytes) (bytes : ∀ x ∈ key, 0 ≤ x ∧ x ≤ 255) :
    ((bucket key).val : Int) = key.foldl (fun h x => (h * 3 + x) % 4) 0 := by
  suffices ∀ seed : Fin 4, ((key.foldl step seed).val : Int) =
      key.foldl (fun h x => (h * 3 + x) % 4) (seed.val : Int) from this 0
  induction key with
  | nil => intro seed; rfl
  | cons x xs ih =>
    intro seed
    simp only [List.foldl_cons]
    rw [ih (fun y hy => bytes y (List.mem_cons_of_mem _ hy)),
        (hashStep seed x (bytes x (by simp))).1]

def compareBytes : Bytes → Bytes → Bool
  | [], [] => true
  | a :: xs, b :: ys => if a ≠ b then false else compareBytes xs ys
  | _, _ => false

def equal (a b : Bytes) : Bool :=
  if a.length ≠ b.length then false else compareBytes a b

theorem equalIff (a b : Bytes) : equal a b = true ↔ a = b := by
  have scan : compareBytes a b = true ↔ a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp [compareBytes]
    | cons x xs ih =>
      cases b with
      | nil => simp [compareBytes]
      | cons y ys => by_cases h : x = y <;> simp [compareBytes, h, ih]
  unfold equal
  split
  · simp; intro eq; subst b; contradiction
  · exact scan

def find : Chain → Bytes → Option Nat
  | [], _ => none
  | e :: xs, k => if equal e.1 k then some 0 else (find xs k).map Nat.succ

def first (xs : Chain) (k : Bytes) : Option Bytes :=
  (xs.find? (fun e => decide (e.1 = k))).map Prod.snd

theorem miss (xs : Chain) (k : Bytes) :
    find xs k = none ↔ ∀ e ∈ xs, e.1 ≠ k := by
  induction xs with
  | nil => simp [find]
  | cons e xs ih => by_cases h : e.1 = k <;> simp [find, equalIff, h, ih]

-- No sorting, hash distribution or uniqueness assumption. Even duplicate
-- keys with different values return the earliest entry in this chain.
theorem found (xs : Chain) (k : Bytes) (i : Nat) (hit : find xs k = some i) :
    ∃ hi : i < xs.length, xs[i].1 = k ∧ first xs k = some xs[i].2 ∧
      ∀ j, (hj : j < i) → (xs[j]'(Nat.lt_trans hj hi)).1 ≠ k := by
  induction xs generalizing i with
  | nil => simp [find] at hit
  | cons e xs ih =>
    by_cases h : e.1 = k
    · simp [find, equalIff, h] at hit
      subst i
      exact ⟨by simp, h, by simp [first, h], by simp⟩
    · simp [find, equalIff, h] at hit
      obtain ⟨j, hj, rfl⟩ := hit
      obtain ⟨bound, same, earliest, prior⟩ := ih j hj
      refine ⟨by simpa using bound, same, ?_, ?_⟩
      · simpa [first, h] using earliest
      · intro m hm
        cases m with
        | zero => exact h
        | succ m => exact prior m (Nat.lt_of_succ_lt_succ hm)

-- The abstract table has a total accessor. Let its out-of-bounds result
-- vary arbitrarily and prove that no search result can observe it.
def table (b : Buckets) (fallback : Bytes) : Table where
  bucket k := (bucket k).val
  find n k := find (b (Fin.ofNat 4 n)) k
  bytes n i := ((b (Fin.ofNat 4 n))[i]?.map Prod.snd).getD fallback

theorem selection (b : Buckets) (fallback k : Bytes) :
    (find (b (bucket k)) k).map ((table b fallback).bytes (bucket k).val) =
      first (b (bucket k)) k := by
  cases hit : find (b (bucket k)) k with
  | none =>
    have absent := (miss _ _).mp hit
    symm
    simpa [first] using absent
  | some i =>
    obtain ⟨bound, _, earliest, _⟩ := found _ _ _ hit
    simp [table, earliest, List.getElem?_eq_getElem bound]

theorem returned (b : Buckets) (fallback k : Bytes) (a : Answers) (key value : Bool)
    (v : Option Bytes) (n : Nat)
    (ran : execute (table b fallback) k a key value = some (.ok v, n)) :
    v = first (b (bucket k)) k := by
  unfold execute at ran
  obtain ⟨_, _, result⟩ := Option.map_eq_some_iff.mp ran
  have ok : (read (table b fallback) k key value).1 = .ok v := congrArg Prod.fst result
  rw [returnedBytes _ _ _ _ _ ok, ← selection b fallback]
  simp [table]

def predicted (k : Bytes) (v : Option Bytes) (a : Answers) : Observation :=
  let key := cost k.length (a 0)
  if key.1 then
    match v with
    | none => (.ok none, key.2)
    | some bytes =>
      let value := cost bytes.length (a key.2)
      (if value.1 then .ok (some bytes) else .error (), key.2 + value.2)
  else (.error (), key.2)

theorem composition (b : Buckets) (fallback k : Bytes) (a : Answers) (r : Observation)
    (keyFits : k.length < 2 ^ 64)
    (valueFits : ∀ e ∈ b (bucket k), e.2.length < 2 ^ 64) :
    (∃ key value, execute (table b fallback) k a key value = some r) ↔
      predicted k (first (b (bucket k)) k) a = r := by
  have safe : ∀ i, (table b fallback).find ((table b fallback).bucket k) k = some i →
      ((table b fallback).bytes ((table b fallback).bucket k) i).length < 2 ^ 64 := by
    intro i hit
    simp [table] at hit
    obtain ⟨bound, _, _, _⟩ := found _ _ _ hit
    simpa [table, List.getElem?_eq_getElem bound] using valueFits _ (List.getElem_mem bound)
  rw [ReadReserve.composition _ _ _ _ keyFits safe, ← selection b fallback]
  cases hit : find (b (bucket k)) k <;> simp [outcome, predicted, table, hit]

run_cmd do
  checkNativeProofAxioms ``hashStep
  checkNativeProofAxioms ``polynomial
  checkNativeProofAxioms ``equalIff
  checkNativeProofAxioms ``miss
  checkNativeProofAxioms ``found
  checkNativeProofAxioms ``selection
  checkNativeProofAxioms ``returned
  checkNativeProofAxioms ``composition

end NativeProof.SearchRead
