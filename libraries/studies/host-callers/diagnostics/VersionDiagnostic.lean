import CompactSignature

/- Independent compact Norito model of version_diagnostic. All positions
   are naturals. The raw result is a span ending at stop, so the model
   neither interprets nor restricts the bytes in that span. -/
namespace VersionDiagnostic

open CompactSignature (Wire little groups varBytes)

-- The vector includes its u64 count. The outer field contains a u32
-- discriminant followed by the length-delimited vector.
def outer (n : Nat) := 4 + groups (n + 8) + (n + 8)
def variantAt (n : Nat) := groups 1 + 1 + groups (outer n)
def countAt (n : Nat) := variantAt n + 4 + groups (n + 8)
def size (n : Nat) := countAt n + 8 + n

def nested (d : Wire) (start n : Nat) (v : Fin 256) : Prop :=
  varBytes d start 1 ∧ d (start + groups 1) = v ∧
  varBytes d (start + (groups 1 + 1)) (outer n) ∧
  little d (start + variantAt n) 4 = 1 ∧
  varBytes d (start + (variantAt n + 4)) (n + 8) ∧
  little d (start + countAt n) 8 = n

def norito (d : Wire) (len start stop : Nat) (v : Fin 256) (raw n : Nat) : Prop :=
  stop ≤ len ∧ stop = raw + n ∧ raw = start + (countAt n + 8) ∧ nested d start n v

-- short_fields, before conversion to bytes. All entries fit for n ≤ 114.
def fields (d : Wire) (start n : Nat) (v : Fin 256) : Prop :=
  (List.range 16).map (fun i => (d (start + i)).val) =
    [1, v.val, n + 13, 1, 0, 0, 0, n + 8, n, 0, 0, 0, 0, 0, 0, 0]

def shortHeader (d : Wire) (len start stop : Nat) : Prop :=
  start + 16 ≤ stop ∧ stop ≤ start + 130 ∧ stop ≤ len ∧
    fields d start (stop - start - 16) (d (start + 1))

theorem one (n : Nat) (h : n < 128) : groups n = 1 := by
  rw [groups, if_pos h]

theorem positive (n : Nat) : 1 ≤ groups n := by
  rw [groups]
  split <;> omega

theorem smallOuter (n : Nat) (h : n ≤ 114) : outer n = n + 13 := by
  rw [outer, one (n + 8) (by omega)]
  omega

theorem smallCount (n : Nat) (h : n ≤ 114) : countAt n = 8 := by
  rw [countAt, variantAt, smallOuter n h, one 1 (by decide),
      one (n + 13) (by omega), one (n + 8) (by omega)]

theorem longer (n : Nat) (h : 115 ≤ n) : 132 ≤ size n := by
  have inner := positive (n + 8)
  have big : 128 ≤ outer n := by unfold outer; omega
  have more : 2 ≤ groups (outer n) := by
    rw [groups, if_neg (by omega)]
    have := positive (outer n / 128)
    omega
  unfold size countAt variantAt
  have := positive 1
  omega

theorem fits (n : Nat) : size n ≤ 130 ↔ n ≤ 114 := by
  by_cases h : n ≤ 114
  · rw [size, smallCount n h]
    omega
  · have := longer n (by omega)
    omega

theorem boundary (d : Wire) (pos : Nat) :
    size 114 = 130 ∧ size 115 = 132 ∧
    (varBytes d pos (outer 114) ↔ (d pos).val = 127) ∧
    (varBytes d pos (outer 115) ↔ (d pos).val = 128 ∧ (d (pos + 1)).val = 1) := by
  have last := smallOuter 114 (by decide)
  have next : outer 115 = 128 := by rw [outer, one (115 + 8) (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [size, smallCount 114 (by decide)]
  · rw [size, countAt, variantAt, next, one 1 (by decide), groups, if_neg (by decide),
        one (128 / 128) (by decide), one (115 + 8) (by decide)]
  · rw [last, varBytes, if_pos (by decide)]
  · rw [next, varBytes, if_neg (by decide), varBytes, if_pos (by decide)]

theorem digit (d : Wire) (pos n : Nat) (h : n < 128) :
    varBytes d pos n ↔ (d pos).val = n := by
  rw [varBytes, if_pos h]

theorem header (d : Wire) (start n : Nat) (v : Fin 256) (h : n ≤ 114) :
    nested d start n v ↔ fields d start n v := by
  have variant : variantAt n = 3 := by
    rw [variantAt, smallOuter n h, one 1 (by decide), one (n + 13) (by omega)]
  rw [nested, variant, smallCount n h, smallOuter n h, one 1 (by decide),
      digit _ _ 1 (by decide), digit _ _ (n + 13) (by omega), digit _ _ (n + 8) (by omega)]
  simp [fields, List.range_succ, little, Nat.add_assoc, Fin.ext_iff, -Fin.val_eq_zero_iff]
  omega

theorem write_exact (d : Wire) (len start stop : Nat) (v : Fin 256) (raw n : Nat)
    (h : n ≤ 114) :
    norito d len start stop v raw n ↔
      stop ≤ len ∧ stop = raw + n ∧ raw = start + 16 ∧ fields d start n v := by
  rw [norito, smallCount n h, header _ _ _ _ h]

theorem equivalent (d : Wire) (len start stop : Nat) (v : Fin 256) (raw n : Nat)
    (short : stop ≤ start + 130) :
    norito d len start stop v raw n ↔
      shortHeader d len start stop ∧ v = d (start + 1) ∧ raw = start + 16 ∧
        n = stop - start - 16 := by
  constructor
  · intro accepted
    have small : n ≤ 114 := by
      obtain ⟨_, last, first, _⟩ := accepted
      apply (fits n).mp
      unfold size
      omega
    have version : v = d (start + 1) := by
      have hv := accepted.2.2.2.2.1
      rw [one 1 (by decide)] at hv
      exact hv.symm
    obtain ⟨bound, last, first, bytes⟩ := (write_exact _ _ _ _ _ _ _ small).mp accepted
    have count : n = stop - start - 16 := by omega
    rw [version, count] at bytes
    exact ⟨⟨by omega, short, bound, bytes⟩, version, first, count⟩
  · rintro ⟨⟨minSize, _, bound, bytes⟩, rfl, rfl, rfl⟩
    exact (write_exact _ _ _ _ _ _ _ (by omega)).mpr ⟨bound, by omega, rfl, bytes⟩

end VersionDiagnostic
