import ResidualStoresTrace

/-!
Materialize the instruction log against byte-addressed memory. A paired
store contributes the lower-addressed word and then its neighbor. These
are sequential final-state semantics with no observation of a partial
write by a racing reader.
-/
namespace NiuePay.A64.Residual.Stores
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxHeartbeats 4000000

def slotAddress (base : Word) (slot : Nat) : Word :=
  base + BitVec.ofNat 64 (8 * slot)

def address (base : Word) (slot k : Nat) : Word :=
  slotAddress base slot + BitVec.ofNat 64 k

def store (base : Word) (m : Memory) (write : Store) : Memory := fun p =>
  let a := (slotAddress base write.slot).toNat
  if a ≤ p.toNat ∧ p.toNat < a + 8 then some (lane write.value (p.toNat - a))
  else m p

def flush (m : Memory) (base : Word) (writes : Log) := writes.foldl (store base) m

/-- The twelve consecutive words occupy exactly 96 aligned, nonwrapping
bytes. A caller provides valid input bytes at the same address. -/
structure RecordAt (m : Memory) (base : Word) (t : Totals) : Prop where
  fit : base.toNat + 96 ≤ 2^64
  aligned : base.toNat % 8 = 0
  bytes : ∀ j k, j < 12 → k < 8 →
    m (address base j k) = some (lane (Entry.opening t j) k)

def outside (base p : Word) := p.toNat < base.toNat ∨ base.toNat + 96 ≤ p.toNat

def Separate (base : Word) (first size : Nat) :=
  base.toNat + 96 ≤ first ∨ first + size ≤ base.toNat

def Framed (base : Word) (m after : Memory) :=
  ∀ p, outside base p → after p = m p

variable {m after : Memory} {base : Word} {s : Totals}

private theorem slotNat (fit : base.toNat + 96 ≤ 2^64) (j : Nat) (hj : j < 12) :
    (slotAddress base j).toNat = base.toNat + 8 * j := by
  rw [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem addressNat (fit : base.toNat + 96 ≤ 2^64)
    (j k : Nat) (hj : j < 12) (hk : k < 8) :
    (address base j k).toNat = base.toNat + 8 * j + k := by
  rw [address, BitVec.toNat_add, slotNat fit j hj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

private theorem appendWord (m : Memory) (base : Word) (t : Totals) (count : Nat) :
    flush m base (firstWords t (count+1)) =
      store base (flush m base (firstWords t count)) ⟨count, Entry.opening t count⟩ := by
  simp only [flush, firstWords, List.range_succ, List.map_append, List.foldl_append]
  rfl

private theorem through (fit : base.toNat + 96 ≤ 2^64) (t : Totals) (count j k : Nat)
    (bound : count ≤ 12) (hj : j < 12) (hk : k < 8) :
    flush m base (firstWords t count) (address base j k) =
      if j < count then some (lane (Entry.opening t j) k) else m (address base j k) := by
  induction count with
  | zero => rw [if_neg (by omega)]; rfl
  | succ l ih =>
    rw [appendWord, store]
    simp only [slotNat fit l bound, addressNat fit j k hj hk]
    by_cases equal : j = l
    · subst j
      rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), ih (by omega)]
      by_cases lt : j < l
      · rw [if_pos lt, if_pos (by omega)]
      · rw [if_neg lt, if_neg (by omega)]

theorem writeImage (before : RecordAt m base s) (t : Totals) :
    RecordAt (flush m base (image t)) base t := by
  refine ⟨before.fit, before.aligned, ?_⟩
  intro j k hj hk
  rw [image, through before.fit t 12 j k (Nat.le_refl _) hj hk, if_pos hj]

def readWord (m : Memory) (base : Word) (j : Nat) : Option Word :=
  little fun k => m (address base j k)

def readTotals (m : Memory) (base : Word) : Option Totals := do
  let rd := readWord m base
  return ⟨← rd 0, ← rd 1, ← rd 2, ← rd 3, ← rd 4, ← rd 5,
          ← rd 6, ← rd 7, ← rd 8, ← rd 9, ← rd 10, ← rd 11⟩

theorem readback (record : RecordAt m base s) : readTotals m base = some s := by
  have word (j : Nat) (hj : j < 12) :
      readWord m base j = some (Entry.opening s j) :=
    littleEndian _ _ fun k hk => record.bytes j k hj hk
  unfold readTotals
  dsimp only
  rw [word 0 (by decide), word 1 (by decide), word 2 (by decide), word 3 (by decide),
      word 4 (by decide), word 5 (by decide), word 6 (by decide), word 7 (by decide),
      word 8 (by decide), word 9 (by decide), word 10 (by decide), word 11 (by decide)]
  rfl

theorem unchanged (before : RecordAt m base s) (t : Totals) :
    Framed base m (flush m base (image t)) := by
  intro p out
  unfold outside at out
  have all (count : Nat) (small : count ≤ 12) :
      flush m base (firstWords t count) p = m p := by
    induction count with
    | zero => rfl
    | succ k ih =>
      rw [appendWord, store]
      simp only [slotNat before.fit k small]
      rw [if_neg (by omega), ih (by omega)]
  exact all _ (Nat.le_refl _)

theorem stableColumns {b : Bases} {n : Lengths} {data : Data}
    (backing : Backing m b n data)
    (apart : ∀ c, c < 8 → Separate base (b c).toNat (n.kind.toNat * stride c))
    (framed : Framed base m after) : Backing after b n data := by
  apply Bytes.stable backing
  intro c hc p hlo hhi
  apply framed
  have h := apart c hc
  unfold Separate at h
  unfold outside
  omega

/-- The output stores cannot affect the private 544-byte frame, including
the 160-byte register save area, or the stack argument at the incoming SP. -/
theorem stack (sp : Word) (apart : Separate base (sp.toNat - 544) 552)
    (framed : Framed base m after) (p : Word)
    (lo : sp.toNat - 544 ≤ p.toNat) (hi : p.toNat < sp.toNat + 8) : after p = m p := by
  apply framed
  unfold Separate at apart
  unfold outside
  omega

#print axioms writeImage
#print axioms readback
#print axioms unchanged
#print axioms stableColumns
#print axioms stack
end NiuePay.A64.Residual.Stores
