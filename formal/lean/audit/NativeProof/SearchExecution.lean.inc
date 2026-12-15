import SearchRead

/-!
Projection of the executable search loops. The driver distinguishes the
saved cursor from the incremented cursor. A failed checked operation or
exhausted fuel yields none. The inner Option in locate represents a
successful miss. A hit exits immediately without running the suffix.
-/
namespace NativeProof.SearchExecution
open GetAllocation SearchRead

variable {α : Type}

def word (x : Nat) : Option Nat := if x < 2 ^ 64 then some x else none

def widen (x : Int) : Option Nat :=
  if 0 ≤ x ∧ x ≤ 255 then some x.toNat else none

def drive (inc : Nat) (body : Nat → Nat → α → Option (Sum α α)) (limit : Nat) :
    Nat → Nat → α → Option α
  | 0, _, _ => none
  | fuel + 1, cursor, state =>
    if cursor < limit then
      match word (cursor + inc) with
      | none => none
      | some next =>
        match body cursor next state with
        | none => none
        | some (.inl more) => drive inc body limit fuel next more
        | some (.inr result) => some result
    else some state

@bodies@

private theorem current (pre : List α) (x : α) (xs : List α) :
    (pre ++ x :: xs)[pre.length]? = some x := by
  rw [List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

private theorem advance (i limit : Nat) (room : i < limit) (bound : limit < 2 ^ 64) :
    word (i + 1) = some (i + 1) := by
  exact if_pos (by omega)

private theorem hash_body (pre : Bytes) (x : Int) (xs : Bytes) (h : Fin 4)
    (valid : 0 ≤ x ∧ x ≤ 255) :
    hashBody (pre ++ x :: xs) pre.length (pre.length + 1) h.val =
      some (.inl (step h x).val) := by
  have h₁ : h.val * 3 < 2 ^ 64 := by omega
  have h₂ : h.val * 3 + x.toNat < 2 ^ 64 := by omega
  simp [hashBody, word, widen, h₁, h₂, valid, step, Fin.val_ofNat]

theorem hash_loop (pre xs : Bytes) (h : Fin 4)
    (valid : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 255) (bound : (pre ++ xs).length < 2 ^ 64) :
    drive 1 (hashBody (pre ++ xs)) (pre ++ xs).length (xs.length + 1) pre.length h.val =
      some (xs.foldl step h).val := by
  induction xs generalizing pre h with
  | nil => simp [drive]
  | cons x xs ih =>
    have room : pre.length < (pre ++ x :: xs).length := by simp
    have rest := ih (pre ++ [x]) (step h x) (fun y hy => valid y (by simp [hy])) (by simpa using bound)
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at rest
    rw [List.length_cons, drive, if_pos room, advance _ _ room bound]
    simp only [hash_body pre x xs h (valid x (by simp)), List.foldl_cons]
    simpa only [List.length_append, List.length_cons] using rest

theorem hash_result (key : Bytes) (valid : ∀ x ∈ key, 0 ≤ x ∧ x ≤ 255)
    (bound : key.length < 2 ^ 64) : hash key = some (bucket key).val :=
  hash_loop [] key 0 valid bound

theorem equal_loop (pa pb a b : Bytes) (same : pa.length = pb.length)
    (len : a.length = b.length) (bound : (pa ++ a).length < 2 ^ 64) :
    drive 1 (sameKeyBody (pa ++ a) (pb ++ b)) (pa ++ a).length (a.length + 1) pa.length true =
      some (compareBytes a b) := by
  induction a generalizing pa pb b with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp len.symm
    subst b
    simp [drive, compareBytes]
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have room : pa.length < (pa ++ x :: xs).length := by simp
      have right := current pb y ys
      rw [← same] at right
      have body : sameKeyBody (pa ++ x :: xs) (pb ++ y :: ys) pa.length (pa.length + 1) true =
          some (if x ≠ y then .inr false else .inl true) := by
        by_cases eq : x = y <;> simp [sameKeyBody, right, eq]
      rw [List.length_cons, drive, if_pos room, advance _ _ room bound]
      simp only [body, compareBytes]
      by_cases eq : x ≠ y
      · simp [eq]
      · have rest := ih (pa ++ [x]) (pb ++ [y]) ys (by simp [same])
          (by simpa using len) (by simpa using bound)
        simpa only [if_neg eq, List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton, List.length_cons] using rest

theorem same_result (a b : Bytes) (bound : a.length < 2 ^ 64) :
    sameKey a b = some (equal a b) := by
  by_cases len : a.length ≠ b.length
  · simp [sameKey, equal, len]
  · rw [sameKey, if_neg len, equal, if_neg len]
    exact equal_loop [] [] a b rfl (by omega) bound

theorem locate_loop (pre xs : Chain) (key : Bytes) (bound : (pre ++ xs).length < 2 ^ 64)
    (sizes : ∀ e ∈ xs, e.1.length < 2 ^ 64) :
    drive 1 (locateBody (pre ++ xs) key) (pre ++ xs).length (xs.length + 1) pre.length none =
      some ((find xs key).map (pre.length + ·)) := by
  induction xs generalizing pre with
  | nil => simp [drive, find]
  | cons e xs ih =>
    have room : pre.length < (pre ++ e :: xs).length := by simp
    have body : locateBody (pre ++ e :: xs) key pre.length (pre.length + 1) none =
        some (if equal e.1 key then .inr (some pre.length) else .inl none) := by
      cases he : equal e.1 key <;> simp [locateBody, same_result _ _ (sizes e (by simp)), he]
    rw [List.length_cons, drive, if_pos room, advance _ _ room bound]
    simp only [body, find]
    cases he : equal e.1 key with
    | true => simp
    | false =>
      have rest := ih (pre ++ [e]) (by simpa using bound) (fun y hy => sizes y (by simp [hy]))
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at rest ⊢
      cases hx : find xs key <;> simp [hx, Nat.add_assoc, Nat.add_comm 1] at rest ⊢ <;> exact rest

theorem locate_result (xs : Chain) (key : Bytes) (bound : xs.length < 2 ^ 64)
    (sizes : ∀ e ∈ xs, e.1.length < 2 ^ 64) : locate xs key = some (find xs key) := by
  simpa [locate] using locate_loop [] xs key bound sizes

/-- No fallback on an out-of-range index. The two Option layers distinguish
an execution failure from a normal reply that the key is absent. -/
def lookup (b : Buckets) (key : Bytes) : Option (Option Bytes) := do
  let i ← hash key
  if h : i < 4 then
    let chain := b ⟨i, h⟩
    match ← locate chain key with
    | none => return none
    | some atIndex =>
      let entry ← chain[atIndex]?
      return some entry.2
  else failure

theorem lookup_result (b : Buckets) (key : Bytes)
    (valid : ∀ x ∈ key, 0 ≤ x ∧ x ≤ 255) (bound : key.length < 2 ^ 64)
    (depth : (b (bucket key)).length < 2 ^ 64)
    (sizes : ∀ e ∈ b (bucket key), e.1.length < 2 ^ 64) :
    lookup b key = some (first (b (bucket key)) key) := by
  simp only [lookup, hash_result key valid bound, Option.bind_eq_bind, Option.bind_some,
    dif_pos (bucket key).isLt, Fin.eta, locate_result _ _ depth sizes]
  cases f : find (b (bucket key)) key with
  | none =>
    have absent := (miss _ _).mp f
    symm
    simpa [first] using absent
  | some i =>
    obtain ⟨hi, _, earliest, _⟩ := found _ _ _ f
    simp [earliest, List.getElem?_eq_getElem hi]

theorem read_result (b : Buckets) (fallback key : Bytes) (a : ReadReserve.Answers)
    (r : ReadReserve.Observation)
    (valid : ∀ x ∈ key, 0 ≤ x ∧ x ≤ 255) (bound : key.length < 2 ^ 64)
    (depth : (b (bucket key)).length < 2 ^ 64)
    (sizes : ∀ e ∈ b (bucket key), e.1.length < 2 ^ 64)
    (values : ∀ e ∈ b (bucket key), e.2.length < 2 ^ 64) :
    (∃ k v, ReadReserve.execute (table b fallback) key a k v = some r) ↔
      ∃ answer, lookup b key = some answer ∧ predicted key answer a = r := by
  rw [SearchRead.composition b fallback key a r bound values, lookup_result _ _ valid bound depth sizes]
  simp

@mutants@

run_cmd do
  checkNativeProofAxioms ``hash_loop
  checkNativeProofAxioms ``hash_result
  checkNativeProofAxioms ``equal_loop
  checkNativeProofAxioms ``same_result
  checkNativeProofAxioms ``locate_loop
  checkNativeProofAxioms ``locate_result
  checkNativeProofAxioms ``lookup_result
  checkNativeProofAxioms ``read_result

end NativeProof.SearchExecution
