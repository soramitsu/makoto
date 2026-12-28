import Makoto.V2

/-! Branch and integer facts used by the released Windows TLS example.
    These concern the caller's control flow and host contracts. -/
namespace Makoto.S1.TlsPaths
set_option autoImplicit false

/-- A short-circuit disjunction reached its false continuation. The right
    comparison is only available under the left comparison's false guard. -/
theorem bothFalse {l yes right no out : Bool} {P : Prop} [Decidable P]
    (early : l = true → yes = true)
    (test : l = false → right = decide P)
    (copy : l = false → no = right)
    (left : l = true → out = yes)
    (second : l = false → out = no)
    (passed : out = false) : l = false ∧ ¬P := by
  cases l with
  | false =>
    rw [second rfl,copy rfl,test rfl] at passed
    exact ⟨rfl,of_decide_eq_false passed⟩
  | true => rw [left rfl,early rfl] at passed; contradiction

theorem comparison {l : Bool} {P : Prop} [Decidable P]
    (test : l = decide P) (no : l = false) : ¬P :=
  of_decide_eq_false (test.symm.trans no)

/-- The size check casts n only on the path n > 0. -/
theorem sizeGuard {n cap cast : Int} {l yes right no out : Bool}
    (test : l = decide (n ≤ 0)) (early : l = true → yes = true)
    (converted : l = false → cast = n)
    (check : l = false → right = decide (cast > cap))
    (copy : l = false → no = right)
    (left : l = true → out = yes) (second : l = false → out = no) :
    out = false ↔ 0 < n ∧ n ≤ cap := by
  constructor
  · intro good
    obtain ⟨h,reject⟩ := bothFalse early check copy left second good
    have := comparison test h
    rw [converted h] at reject
    omega
  · intro valid
    have h : l = false := by rw [test,decide_eq_false_iff_not]; omega
    rw [second h,copy h,check h,converted h,decide_eq_false_iff_not]
    omega

theorem credential {n cap result : Int}
    (bound : result ≤ cap) (missing : result = 0 ↔ n = -2)
    (invalid : n ≠ -2 ∧ (n ≤ 0 ∨ n > cap) → result = -22)
    (valid : 0 < n ∧ n ≤ cap → result = n) :
    result = -22 ∨ (0 ≤ result ∧ result ≤ cap) := by
  by_cases absent : n = -2
  · have := missing.mpr absent
    omega
  by_cases good : 0 < n ∧ n ≤ cap
  · have := valid good
    omega
  exact .inl (invalid ⟨absent,by omega⟩)

theorem word {n : Int} (lo : ¬n < 0) (size : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    0 ≤ n ∧ n ≤ 18446744073709551615 := by omega

theorem positiveWord {n : Int} (lo : ¬n ≤ 0) (size : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    0 ≤ n ∧ n ≤ 18446744073709551615 := word (by omega) size

theorem oneWord {n : Int} (lo : ¬n < 1) (size : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807) :
    0 ≤ n ∧ n ≤ 18446744073709551615 := word (by omega) size

theorem port {n : Int} (lo : ¬n ≤ 0) (hi : ¬n > 65535) : 0 ≤ n ∧ n ≤ 65535 := by omega

theorem credentialLimit {z tmp n cast : Int} {buf next : List Int}
    (result : z = -22 ∨ 0 ≤ z ∧ z ≤ Seq.len buf)
    (after : next = buf) (read : tmp = z) (saved : n = tmp)
    (converted : cast = n) (nonneg : 0 ≤ cast) : cast ≤ Seq.len next := by rw [after]; omega

theorem status {z : Int} (range : (-4095 ≤ z ∧ z ≤ -1) ∨ z = 0) :
    -4095 ≤ z ∧ z ≤ 0 := by omega

/-- A bound for an intermediate of the five-byte port calculation.
    A loaded byte alone suffices, regardless of the earlier digit tests. -/
structure Limited (x m : Int) : Prop where
  lo : 0 ≤ x
  hi : x ≤ m

variable {x y m n : Int}

theorem byte (ok : 0 ≤ x ∧ x ≤ 255) : Limited x 255 := ⟨ok.1,ok.2⟩

theorem Limited.moved (v : Limited x m) (copy : y = x) : Limited y m := copy.symm ▸ v

theorem Limited.scaled (v : Limited x m) (k : Nat) : Limited (x*k) (m*k) :=
  ⟨Int.mul_nonneg v.lo (by omega),Int.mul_le_mul_of_nonneg_right v.hi (by omega)⟩

theorem Limited.plus (a : Limited x m) (b : Limited y n) : Limited (x+y) (m+n) :=
  ⟨Int.add_nonneg a.lo b.lo,Int.add_le_add a.hi b.hi⟩

theorem Limited.fits (v : Limited x m) (high : m ≤ 9223372036854775807) :
    -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := by
  obtain ⟨lo,hi⟩ := v
  omega

theorem Limited.adjust (v : Limited x m) (high : m ≤ 9223372036854775807) :
    -9223372036854775808 ≤ x - 533328 ∧ x - 533328 ≤ 9223372036854775807 := by
  obtain ⟨lo,hi⟩ := v
  omega

/-- The example uses an empty slice and a singleton byte string. -/
theorem empty :
    (0 ≤ Seq.len ([] : List Int) ∧ (Seq.len ([] : List Int) ≤ 18446744073709551615 ∧
     ∀ i : Int, 0 ≤ i → i < Seq.len ([] : List Int) →
       0 ≤ Seq.get ([] : List Int) i ∧ Seq.get ([] : List Int) i ≤ 255)) := by
  refine ⟨by decide,by decide,?_⟩
  intro i lo hi
  simp [Seq.len] at hi
  omega

theorem singleton :
    0 ≤ Seq.len [(65 : Int)] ∧ (Seq.len [(65 : Int)] ≤ 18446744073709551615 ∧
      ∀ i : Int, 0 ≤ i → i < Seq.len [(65 : Int)] →
        0 ≤ Seq.get [(65 : Int)] i ∧ Seq.get [(65 : Int)] i ≤ 255) := by
  refine ⟨by decide,by decide,?_⟩
  intro i lo hi
  simp [Seq.len] at hi
  have : i = 0 := by omega
  subst i
  decide

end Makoto.S1.TlsPaths
