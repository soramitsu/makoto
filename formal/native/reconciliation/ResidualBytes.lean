import ResidualLinked

/-!
Relate the selected columns of the residual machine to byte addresses.
These are the bases after slicing. Immutable columns may overlap. The
premises state alignment, size and the initial byte contents. Missing
bytes fail the read, even for a column unused by one receipt kind.
-/
namespace NiuePay.A64.Residual.Bytes
open NiuePay.Batch
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Byte := BitVec 8
abbrev Memory := Word → Option Byte
abbrev Bases := Nat → Word
abbrev Data := AdaptiveBatch.Columns

def stride (c : Nat) := if c = 0 ∨ c = 7 then 1 else 8
def lane (x : Word) (j : Nat) : Byte := x.extractLsb' (8 * j) 8

def field (r : Row) (c j : Nat) : Byte :=
  match c with
  | 0 => r.k
  | 1 => lane r.s j
  | 2 => lane r.c j
  | 3 => lane r.w j
  | 4 => lane r.n j
  | 5 => lane r.ac j
  | 6 => lane r.af j
  | _ => r.f

def atByte (b : Bases) (c i j : Nat) := (b c).toNat + i * stride c + j

structure Backing (m : Memory) (b : Bases) (n : Lengths) (data : Data) : Prop where
  fit : ∀ c, c < 8 → (b c).toNat + n.kind.toNat * stride c ≤ 2^64
  aligned : ∀ c, c < 8 → (b c).toNat % stride c = 0
  bytes : ∀ c i j, c < 8 → i < n.kind.toNat → j < stride c →
    m (BitVec.ofNat 64 (atByte b c i j)) = some (field (data i) c j)

def address (b : Bases) (c i j : Nat) :=
  b c + BitVec.ofNat 64 (i * stride c) + BitVec.ofNat 64 j

def load (m : Memory) (b : Bases) (c i : Nat) := fun j => m (address b c i j)

variable {m m' : Memory} {b : Bases} {n : Lengths} {data : Data}

theorem location (h : Backing m b n data) (c i j : Nat)
    (hc : c < 8) (hi : i < n.kind.toNat) (hj : j < stride c) :
    (address b c i j).toNat = atByte b c i j ∧
    atByte b c i j < (b c).toNat + n.kind.toNat * stride c := by
  have bound := Nat.mul_le_mul_right (stride c) hi
  rw [Nat.succ_mul] at bound
  have := h.fit c hc
  unfold address atByte
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i * stride c < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (show (b c).toNat + i * stride c < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem readByte (h : Backing m b n data) (c i j : Nat)
    (hc : c < 8) (hi : i < n.kind.toNat) (hj : j < stride c) :
    load m b c i j = some (field (data i) c j) := by
  have eq := (location h c i j hc hi hj).1
  have present := h.bytes c i j hc hi hj
  rw [← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq] at present
  exact present

def little (f : Nat → Option Byte) : Option Word := do
  let b0 ← f 0
  let b1 ← f 1
  let b2 ← f 2
  let b3 ← f 3
  let b4 ← f 4
  let b5 ← f 5
  let b6 ← f 6
  let b7 ← f 7
  return b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem littleEndian (f : Nat → Option Byte) (x : Word)
    (ok : ∀ j, j < 8 → f j = some (lane x j)) : little f = some x := by
  unfold little
  rw [ok 0 (by decide), ok 1 (by decide), ok 2 (by decide), ok 3 (by decide),
      ok 4 (by decide), ok 5 (by decide), ok 6 (by decide), ok 7 (by decide)]
  change some (lane x 7 ++ lane x 6 ++ lane x 5 ++ lane x 4 ++ lane x 3 ++
    lane x 2 ++ lane x 1 ++ lane x 0) = some x
  unfold lane
  repeat' (rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'] <;> try rfl)
  exact congrArg some BitVec.extractLsb'_eq_self

def read (m : Memory) (b : Bases) (i : Nat) : Option Row := do
  let kind ← load m b 0 i 0
  let s ← little (load m b 1 i)
  let c ← little (load m b 2 i)
  let w ← little (load m b 3 i)
  let n ← little (load m b 4 i)
  let ac ← little (load m b 5 i)
  let af ← little (load m b 6 i)
  let f ← load m b 7 i 0
  return ⟨kind, s, c, w, n, ac, af, f⟩

theorem exactRow (h : Backing m b n data) (i : Nat) (hi : i < n.kind.toNat) :
    read m b i = some (data i) := by
  unfold read
  rw [readByte h 0 i 0 (by decide) hi (by decide),
    littleEndian _ (data i).s (fun j hj => readByte h 1 i j (by decide) hi hj),
    littleEndian _ (data i).c (fun j hj => readByte h 2 i j (by decide) hi hj),
    littleEndian _ (data i).w (fun j hj => readByte h 3 i j (by decide) hi hj),
    littleEndian _ (data i).n (fun j hj => readByte h 4 i j (by decide) hi hj),
    littleEndian _ (data i).ac (fun j hj => readByte h 5 i j (by decide) hi hj),
    littleEndian _ (data i).af (fun j hj => readByte h 6 i j (by decide) hi hj),
    readByte h 7 i 0 (by decide) hi (by decide)]
  rfl

def kinds (m : Memory) (b : Bases) (j : Nat) := (load m b 0 j 0).getD 0

theorem sample (h : Backing m b n data) (large : 1024 ≤ n.kind.toNat) :
    Selector.measured.value (kinds m b) = count data := by
  have eq (j : Nat) (hj : j ≤ 256) : kinds m b j = (data j).k := by
    rw [kinds, readByte h 0 j 0 (by decide) (by omega) (by decide)]
    rfl
  have pre (j : Nat) (hj : j ≤ 256) :
      Selector.changes (kinds m b) j = Selector.changes (fun t => (data t).k) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Selector.changes, Selector.changes, ih (by omega), eq _ hj, eq j (by omega)]
  rw [count, ← BitVec.toNat_inj, Selector.measuredCount, Selector.measuredCount]
  exact pre _ (by decide)

-- Any stores outside the column intervals preserve the complete relation.
theorem stable (h : Backing m b n data)
    (writes : ∀ c, c < 8 → ∀ p : Word, (b c).toNat ≤ p.toNat →
      p.toNat < (b c).toNat + n.kind.toNat * stride c → m' p = m p) :
    Backing m' b n data := by
  refine ⟨h.fit, h.aligned, ?_⟩
  intro c i j hc hi hj
  obtain ⟨loc, bound⟩ := location h c i j hc hi hj
  rw [← loc, BitVec.ofNat_toNat, BitVec.setWidth_eq, writes c hc]
  · exact readByte h c i j hc hi hj
  · rw [loc, atByte]; omega
  · rwa [loc]

/-- Invalid shapes need no column contents. On a valid shape all row
reads succeed and the sample is exact when the large path takes it. -/
theorem batchFromBytes (s : Totals) (h : n.valid → Backing m b n data) :
    let changes := if n.valid ∧ 1024 ≤ n.kind.toNat then Selector.measured.value (kinds m b) else 0
    Adaptive.walk machine n s (read m b) n.kind.toNat (machine.enter n s changes) =
      AdaptiveBatch.execute (AdaptiveBatch.implementation .residual) n s data := by
  intro changes
  rw [AdaptiveBatch.agreement (AdaptiveBatch.allRows .residual)]
  by_cases valid : n.valid
  · apply Adaptive.agreementRead equations _ _ _ _ (fun _ => AdaptiveBatch.length _ _ _)
    intro j lt
    rw [AdaptiveBatch.readAt data _ _ j lt, Nat.zero_add]
    exact exactRow (h valid) j lt
  · rw [Adaptive.immediate equations _ _ _ _ (.inl valid), if_neg valid, DeltaTotal.run,
      DeltaInput.invalid valid]

#print axioms location
#print axioms littleEndian
#print axioms exactRow
#print axioms sample
#print axioms stable
#print axioms batchFromBytes
end NiuePay.A64.Residual.Bytes
