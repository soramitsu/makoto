import audit.NativeProof.WriterText

namespace NativeProof.WriterText
open WriterMachine CertificateWriterSource

private theorem small_power {n k : Nat} (word : n < 2^64) (le : 10^k ≤ n) : k ≤ 19 := by
  apply Decidable.byContradiction
  intro large
  have : 10^20 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem power_pos (k : Nat) : 0 < 10^k := Nat.pow_pos (by decide)

/-- The first loop finds the largest power of ten that is at most n. -/
private theorem first_loop {n : Nat} {cond : Nat × Nat → Option Bool} {body : Nat × Nat → Option (Nat × Nat)}
    (word : n < 2^64)
    (test : ∀ size top, 0 < top → cond (size,top) = some (decide (n / top ≥ 10)))
    (round : ∀ size top, top * 10 < 2^64 → size + 1 < 2^64 → body (size,top) = some (size+1,top*10)) :
    ∀ f k, k ≤ 19 → 20 ≤ f + k → (k = 0 ∨ 10^k ≤ n) →
    ∃ m, loop cond body f (k+1,10^k) = some (m+1,10^m) ∧ n / 10^m < 10 ∧ (m = 0 ∨ 10^m ≤ n) := by
  intro f
  induction f with
  | zero => intro k a b; omega
  | succ f ih =>
    intro k a b c
    have pos := power_pos k
    by_cases more : n / 10^k ≥ 10
    · have next : 10^(k+1) ≤ n := by
        rw [Nat.pow_succ,Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le pos).mp more
      obtain ⟨m,run,rest⟩ := ih (k+1) (small_power word next) (by omega) (.inr next)
      refine ⟨m,?_,rest⟩
      have fits : 10^k * 10 < 2^64 := Nat.lt_of_le_of_lt next word
      rw [loop,test _ _ pos,Option.bind_some,decide_eq_true more,if_pos rfl,round _ _ fits (by omega),Option.bind_some]
      exact run
    · exact ⟨k,by rw [loop,test _ _ pos,Option.bind_some,decide_eq_false more]; rfl,by omega,c⟩

/-- The digits of n from the place of 10^m down. -/
private def places (n : Nat) : Nat → Bytes
  | 0 => [byte (48 + n % 10)]
  | m+1 => byte (48 + n / 10^(m+1) % 10) :: places n m

private theorem second_loop {n : Nat} {cond : Bytes × Nat × Nat → Option Bool} {body : Bytes × Nat × Nat → Option (Bytes × Nat × Nat)}
    (test : ∀ out size top, cond (out,size,top) = some (decide (size > 0)))
    (round : ∀ out size top, 0 < top → 0 < size →
      body (out,size,top) = some (out ++ [byte (48 + n / top % 10)],size-1,if top ≥ 10 then top / 10 else top)) :
    ∀ m f out, m + 2 ≤ f → loop cond body f (out,m+1,10^m) = some (out ++ places n m,0,1) := by
  intro m
  induction m with
  | zero =>
    intro f out a
    obtain ⟨f,rfl⟩ : ∃ g, f = g+2 := ⟨f-2,by omega⟩
    rw [loop,test,Option.bind_some,decide_eq_true (by omega),if_pos rfl,round _ _ _ (power_pos 0) (by omega),
      Option.bind_some,loop,test]
    simp [places]
  | succ m ih =>
    intro f out a
    obtain ⟨f,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
    have ge : 10^(m+1) ≥ 10 := by have := power_pos m; rw [Nat.pow_succ]; omega
    have down : 10^(m+1) / 10 = 10^m := by rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)
    rw [loop,test,Option.bind_some,decide_eq_true (by omega),if_pos rfl,round _ _ _ (power_pos _) (by omega),
      Option.bind_some,if_pos ge,down]
    refine (ih f _ (by omega)).trans ?_
    simp [places]

private theorem shift (n m : Nat) : n / 10^(m+1) = n / 10 / 10^m := by
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

private theorem places_last (n : Nat) : ∀ m, places n (m+1) = places (n/10) m ++ [byte (48 + n % 10)]
  | 0 => by simp [places]
  | m+1 => by rw [places,places_last n m,places,shift n (m+1)]; rfl

private theorem one_digit (n : Nat) (h : n < 10) : utf8 (String.singleton (Nat.digitChar n)) = [byte (48+n)] := by
  have all : ∀ n : Fin 10, utf8 (String.singleton (Nat.digitChar n.val)) = [byte (48+n.val)] := by decide +kernel
  exact all ⟨n,h⟩

private theorem places_text : ∀ m n, n / 10^m < 10 → (m = 0 ∨ 10^m ≤ n) → places n m = utf8 (Nat.repr n)
  | 0, n, a, _ => by
    have small : n < 10 := by simpa using a
    rw [Nat.repr_of_lt small,one_digit n small,places,Nat.mod_eq_of_lt small]
  | m+1, n, a, b => by
    have le : 10^(m+1) ≤ n := by omega
    have ge : 10 ≤ n := by have := power_pos m; rw [Nat.pow_succ] at le; omega
    have low : m = 0 ∨ 10^m ≤ n / 10 := .inr ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [← Nat.pow_succ]; exact le))
    rw [places_last,places_text m (n/10) (by rw [← shift]; exact a) low,Nat.repr_of_ge ge,utf8_append,
      one_digit _ (Nat.mod_lt _ (by decide))]

/-- The statements after the first loop. -/
private theorem first_then {n f : Nat} {cond : Nat × Nat → Option Bool} {body : Nat × Nat → Option (Nat × Nat)}
    {next : Nat × Nat → Option τ} {r : Option τ} (word : n < 2^64) (fuel : 20 ≤ f)
    (test : ∀ size top, 0 < top → cond (size,top) = some (decide (n / top ≥ 10)))
    (round : ∀ size top, top * 10 < 2^64 → size + 1 < 2^64 → body (size,top) = some (size+1,top*10))
    (rest : ∀ m, n / 10^m < 10 → (m = 0 ∨ 10^m ≤ n) → next (m+1,10^m) = r) :
    (loop cond body f (1,1)).bind next = r := by
  obtain ⟨m,run,last,low⟩ := first_loop word test round f 0 (by omega) (by omega) (.inl rfl)
  rw [show ((1,1) : Nat × Nat) = (0+1,10^0) from rfl,run]
  exact rest m last low

/-- The statements after the second loop. -/
private theorem second_then {n f m : Nat} {out : Bytes} {cond : Bytes × Nat × Nat → Option Bool}
    {body : Bytes × Nat × Nat → Option (Bytes × Nat × Nat)} {next : Bytes × Nat × Nat → Option τ} {r : Option τ}
    (fuel : m + 2 ≤ f) (test : ∀ out size top, cond (out,size,top) = some (decide (size > 0)))
    (round : ∀ out size top, 0 < top → 0 < size →
      body (out,size,top) = some (out ++ [byte (48 + n / top % 10)],size-1,if top ≥ 10 then top / 10 else top))
    (rest : next (out ++ places n m,0,1) = r) :
    (loop cond body f (out,m+1,10^m)).bind next = r := by
  rw [second_loop test round m f out fuel]
  exact rest

theorem number_eq {e : Env} (h : Ready e) (out : Bytes) (n : Nat) (word : n < 2^64) :
    cat_number e out n = some (out ++ utf8 (toString n)) := by
  have big := h.fuel
  change (loop _ _ e.fuel (1,1)).bind _ = _
  refine first_then word (by omega) ?_ ?_ ?_
  · intro size top pos
    change (div n top).bind _ = _
    rw [div,if_neg (by omega)]; rfl
  · intro size top a b
    change (mul top 10).bind _ = _
    rw [mul,if_pos a,Option.bind_some]
    change (add size 1).bind _ = _
    rw [add,if_pos b]; rfl
  intro m last low
  have most : m ≤ 19 := by
    rcases low with z | le
    · omega
    · exact small_power word le
  change (reserve e out (m+1)).bind _ = _
  rw [reserve,h.grow,if_pos rfl,Option.bind_some]
  refine second_then (n := n) (by omega) (fun _ _ _ => rfl) ?_ ?_
  · intro out size top pos some_left
    have d : n / top % 10 < 10 := Nat.mod_lt _ (by decide)
    change (div n top).bind _ = _
    rw [div,if_neg (by omega),Option.bind_some]
    change (rem (n / top) 10).bind _ = _
    rw [rem,if_neg (by decide),Option.bind_some]
    change (add 48 (n / top % 10)).bind _ = _
    rw [add,if_pos (by omega),Option.bind_some]
    change (toByte (48 + n / top % 10)).bind _ = _
    rw [toByte,if_pos (by omega),Option.bind_some]
    have less : sub size 1 = some (size-1) := by rw [sub,if_pos (by omega)]
    have tenth : div top 10 = some (top/10) := by rw [div,if_neg (by decide)]
    by_cases ten : top ≥ 10
    · simp only [decide_eq_true ten,if_true,tenth,less,Option.bind_some,if_pos ten]
    · simp only [decide_eq_false ten,Bool.false_eq_true,if_false,less,Option.bind_some,if_neg ten]
  · change some (out ++ places n m) = _
    rw [places_text m n last low]; rfl

end NativeProof.WriterText
