import ProjectionLive

/-!
A caller keeps eight column buffers between batches. Clearing changes
the lengths only. A guard models the limit on the input batch, so each
push can reuse its allocation. Live bytes must match the fresh fold.
Bytes beyond each new length keep their previous values.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def clear (vs : Vectors) : Vectors := fun c => {vs c with len := 0}

def spare (vs : Vectors) : Bool :=
  (List.range 8).all fun c => decide ((vs c).len < (vs c).cap)

def attempt (vs : Vectors) : List Receipt → Option Vectors
  | [] => some vs
  | r :: rest => if spare vs then attempt (append stores vs (project r)) rest else none

def refill (old : Vectors) (rs : List Receipt) := attempt (clear old) rs

structure Reused (old out : Vectors) (rs : List Receipt) : Prop where
  size : ∀ c, c < 8 → (out c).len = rs.length
  capacity : ∀ c, c < 8 → (out c).cap = (old c).cap
  live : ∀ c, c < 8 → ∀ k, k < rs.length * stride (wide c) →
    (out c).bytes k = (direct rs c).bytes k
  tail : ∀ c, c < 8 → ∀ k, rs.length * stride (wide c) ≤ k →
    (out c).bytes k = (old c).bytes k

variable {old vs out : Vectors} {rs : List Receipt}

theorem spareEq (vs : Vectors) : spare vs = true ↔ ∀ c, c < 8 → (vs c).len < (vs c).cap := by
  simp only [spare, List.all_eq_true, List.mem_range, decide_eq_true_eq]

theorem noGrowth (ok : spare vs = true) (c : Nat) (hc : c < 8) :
    reserve (wide c) (vs c) = vs c := by
  rw [reserve, if_neg (Nat.ne_of_lt ((spareEq vs).mp ok c hc))]

private theorem keep (r : Row) (c : Nat) (v : Buffer) (k : Nat)
    (lt : k < v.len * stride (wide c)) :
    (push r c (wide c) v).bytes k = v.bytes k := by
  simp only [push, if_neg (show ¬ (v.len * stride (wide c) ≤ k ∧
    k < v.len * stride (wide c) + stride (wide c)) by omega)]
  rw [reserve]
  split <;> simp [lt]

private theorem cleared (old : Vectors) : Reused old (clear old) [] := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ _ _ _ => rfl⟩
  simp

theorem extend (state : Reused old vs rs) (ok : spare vs = true) (r : Receipt) :
    Reused old (append stores vs (project r)) (rs ++ [r]) := by
  have step : direct (rs ++ [r]) = append stores (direct rs) (project r) := by
    rw [direct, List.foldl_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [each _ _ c hc]
    simp [push, state.size c hc]
  · intro c hc
    rw [each _ _ c hc]
    simp only [push, noGrowth ok c hc, state.capacity c hc]
  · intro c hc k hk
    rw [each _ _ c hc, step, each _ _ c hc]
    have len : (direct rs c).len = rs.length := (directPacked rs c hc).size.trans (List.length_map project)
    by_cases before : k < rs.length * stride (wide c)
    · rw [keep _ _ _ _ (by rw [state.size c hc]; exact before),
        keep _ _ _ _ (by rw [len]; exact before)]
      exact state.live c hc k before
    · simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.succ_mul] at hk
      simp only [push, state.size c hc, len, if_pos (And.intro (Nat.le_of_not_lt before) hk)]
  · intro c hc k hk
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.succ_mul] at hk
    rw [each _ _ c hc]
    simp only [push, state.size c hc, noGrowth ok c hc, if_neg (show ¬ (rs.length * stride (wide c) ≤ k ∧
      k < rs.length * stride (wide c) + stride (wide c)) by omega)]
    exact state.tail c hc k (by omega)

private theorem run (rs : List Receipt) {prior : List Receipt}
    (state : Reused old vs prior)
    (fits : ∀ c, c < 8 → prior.length + rs.length ≤ (old c).cap) :
    ∃ out, attempt vs rs = some out ∧ Reused old out (prior ++ rs) := by
  induction rs generalizing prior vs with
  | nil => exact ⟨vs, rfl, by simpa using state⟩
  | cons r rest ih =>
    have ok : spare vs = true := by
      apply (spareEq _).mpr
      intro c hc
      rw [state.size c hc, state.capacity c hc]
      have enough := fits c hc
      rw [List.length_cons] at enough
      omega
    obtain ⟨out, done, next⟩ := ih (extend state ok r) (by
      intro c hc
      have enough := fits c hc
      simp only [List.length_cons, List.length_append, List.length_nil] at enough ⊢
      omega)
    exact ⟨out, by rw [attempt, if_pos ok, done], by simpa using next⟩

theorem refilled (old : Vectors) (rs : List Receipt)
    (fits : ∀ c, c < 8 → rs.length ≤ (old c).cap) :
    ∃ out, refill old rs = some out ∧ Reused old out rs := by
  simpa [refill] using run rs (cleared old) (by simpa using fits)

private theorem tooLong (rs : List Receipt) (c : Nat) (hc : c < 8)
    (valid : (vs c).len ≤ (vs c).cap) (too : (vs c).cap < (vs c).len + rs.length) :
    attempt vs rs = none := by
  induction rs generalizing vs with
  | nil => simp at too; omega
  | cons r rest ih =>
    rw [attempt]
    split
    · rename_i ok
      have left := (spareEq vs).mp ok c hc
      rw [List.length_cons] at too
      apply ih <;> rw [each _ _ c hc] <;> simp only [push, noGrowth ok c hc] <;> omega
    · rfl

theorem oversized (c : Nat) (hc : c < 8) (too : (old c).cap < rs.length) :
    refill old rs = none :=
  tooLong rs c hc (Nat.zero_le _) (by simpa [clear] using too)

/-- The visible rows of a reused buffer are identical to the corresponding
slice of the complete vector, including the last short or empty slice. -/
theorem refillWindow (old : Vectors) (rs : List Receipt) (start : Nat)
    (space : ∀ c, c < 8 → 65535 ≤ (old c).cap) :
    let batch := (rs.drop start).take 65535
    ∃ out, refill old batch = some out ∧ Reused old out batch ∧
      ∀ k, k < batch.length → ∀ c, c < 8 → ∀ i, i < stride (wide c) →
        (out c).bytes (k * stride (wide c) + i) =
          (direct rs c).bytes ((start+k) * stride (wide c) + i) := by
  dsimp only
  obtain ⟨out, done, state⟩ := refilled old ((rs.drop start).take 65535) (by
    intro c hc
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) (space c hc))
  refine ⟨out, done, state, ?_⟩
  intro k hk c hc i hi
  have bound := Nat.mul_le_mul_right (stride (wide c)) hk
  rw [Nat.succ_mul] at bound
  rw [state.live c hc _ (by omega)]
  exact sliceByte rs start 65535 k hk c hc i hi

/-- After a shorter refill, the former rows past the new length can
still be present in the allocation. They are never part of its slice. -/
theorem retainedTail {prior : List Receipt} (first : Reused old vs prior)
    (second : Reused vs out rs) (c : Nat) (hc : c < 8) (k : Nat)
    (past : rs.length * stride (wide c) ≤ k) (before : k < prior.length * stride (wide c)) :
    (out c).bytes k = (direct prior c).bytes k :=
  (second.tail c hc k past).trans (first.live c hc k before)

#print axioms spareEq
#print axioms noGrowth
#print axioms extend
#print axioms refilled
#print axioms oversized
#print axioms refillWindow
#print axioms retainedTail
end NiuePay.A64.Deferred.Capture.Projection
