import SeedFields

/-!
The temporary receipt starts at SP + 416. The two paths overwrite
different ranges of this 160-byte slot. A slot gives names to arbitrary
physical bytes, including inactive fields. The witnesses for unused
fields do not require loading those fields in the source language.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Refill
open NiuePay.Batch ColumnMemory Generator
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option format.width 200

abbrev Slot := Nat → Byte

def setBytes (old : Slot) (off size : Nat) (v : Word) : Slot :=
  fun i => if off ≤ i ∧ i < off + size then lane v (i-off) else old i

def Encodes (slot : Slot) (r : Receipt) : Prop :=
  ∃ u : Encoding.Unused, ∀ i, i < 154 → slot i = Encoding.field r u i

/-- In program order. STUR places the high half of the hash first.
The unused timestamp at offset 8 retains its previous contents. -/
def payment (old : Slot) (n f : Word) : Slot :=
  let h : Word := 0x0909090909090909
  let t := setBytes old 138 8 h
  let t := setBytes t 146 8 h
  let t := setBytes t 122 8 h
  let t := setBytes t 130 8 h
  let t := setBytes t 120 2 0x101
  let t := setBytes t 64 8 7
  let t := setBytes t 72 8 Retail.month
  let t := setBytes t 80 8 1
  let t := setBytes t 88 8 f
  let t := setBytes t 96 8 f
  let t := setBytes t 104 8 0
  let t := setBytes t 112 8 n
  let t := setBytes t 0 8 0
  let t := setBytes t 16 8 1
  let t := setBytes t 24 8 7
  let t := setBytes t 32 8 Retail.month
  let t := setBytes t 40 8 1
  let t := setBytes t 48 8 n
  setBytes t 56 8 f

/-- The entire inactive assessment and hash stay in the slot. -/
def maintenance (old : Slot) (v w : Word) : Slot :=
  let t := setBytes old 120 2 0
  let t := setBytes t 64 8 7
  let t := setBytes t 72 8 Retail.month
  let t := setBytes t 80 8 1
  let t := setBytes t 88 8 v
  let t := setBytes t 96 8 w
  let t := setBytes t 104 8 (v-w)
  let t := setBytes t 112 8 0
  let t := setBytes t 0 8 1
  let t := setBytes t 8 8 (Retail.month+1)
  setBytes t 16 8 0

private def bits (s : Slot) (p n : Nat) := List.ofFn fun j : Fin (8*n) =>
  (s (p+j.val/8)).getLsbD (j.val%8)

private def pack (s : Slot) (p n : Nat) : BitVec (8*n) :=
  (BitVec.ofBoolListLE (bits s p n)).cast (by simp [bits])

private theorem unpack (s : Slot) (p n k : Nat) (lt : k < n) :
    (pack s p n).extractLsb' (8*k) 8 = s (p+k) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have bound : 8*k+i < (bits s p n).length := by
    rw [bits,List.length_ofFn]
    omega
  rw [BitVec.getElem_extractLsb',pack,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  simp only [bits,Option.getD_some,List.getElem_ofFn]
  rw [show (8*k+i)/8 = k by omega, show (8*k+i)%8 = i by omega,
      BitVec.getLsbD_eq_getElem hi]

def view (slot : Slot) (p : Word) : Memory := fun q =>
  if p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 160 then some (slot (q.toNat-p.toNat)) else none

theorem projected {slot : Slot} {r : Receipt} (h : Encodes slot r)
    (p : Word) (fit : p.toNat + 160 < 2^64) :
    loadRow (view slot p) p = some (project r) := by
  obtain ⟨u, fields⟩ := h
  apply loaded
  apply Encoding.readable (u := u)
  intro i hi
  rw [view, position (by omega), if_pos (by omega), Nat.add_sub_cancel_left, fields i hi]

attribute [local irreducible] pack

private def stale (old : Slot) : Encoding.Unused :=
  ⟨pack old 8 8, ⟨pack old 24 8,pack old 32 8,pack old 40 8,pack old 48 8,pack old 56 8⟩,
    pack old 122 32⟩

private theorem write {old : Slot} {off size : Nat} {x : Word} {i : Nat} {b : Byte}
    (hit : off ≤ i ∧ i < off+size → lane x (i-off) = b)
    (skip : ¬(off ≤ i ∧ i < off+size) → old i = b) : setBytes old off size x i = b := by
  unfold setBytes
  split
  · exact hit (by assumption)
  · exact skip (by assumption)

private theorem storedWord {r : Receipt} {u : Encoding.Unused} {i : Nat} {x : Word}
    (j : Nat) (h : j*8 ≤ i ∧ i < j*8+8)
    (live : j < 15) (eq : Encoding.slot r u j = x) :
    lane x (i-j*8) = Encoding.field r u i := by
  rw [Encoding.field,if_pos (by omega),show i/8 = j by omega,eq,show i%8 = i-j*8 by omega]

private theorem sameHash : ∀ i : Fin 32, ∀ j : Fin 8,
    lane 0x0909090909090909 j.val = nine.extractLsb' (8*i.val) 8 := by decide +kernel

private theorem hashByte {old : Slot} {n f : Word} {i off : Nat}
    (h : off ≤ i ∧ i < off+8) (lo : 122 ≤ off) (hi : i < 154) :
    lane 0x0909090909090909 (i-off) = Encoding.field (feeRow n f) (stale old) i := by
  rw [Encoding.field,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact sameHash ⟨i-122,by omega⟩ ⟨i-off,by omega⟩

theorem payLayout (old : Slot) (n f : Word) (i : Nat) (hi : i < 154) :
    payment old n f i = if 8 ≤ i ∧ i < 16 then old i
      else Encoding.field (feeRow n f) (stale old) i := by
  split
  · simp (disch := omega) only [payment,setBytes,if_neg]
  · dsimp only [payment]
    refine write (fun h => storedWord 7 h (by decide) rfl) (fun h7 => ?_)
    refine write (fun h => storedWord 6 h (by decide) rfl) (fun h6 => ?_)
    refine write (fun h => storedWord 5 h (by decide) rfl) (fun h5 => ?_)
    refine write (fun h => storedWord 4 h (by decide) rfl) (fun h4 => ?_)
    refine write (fun h => storedWord 3 h (by decide) rfl) (fun h3 => ?_)
    refine write (fun h => storedWord 2 h (by decide) rfl) (fun h2 => ?_)
    refine write (fun h => storedWord 0 h (by decide) rfl) (fun h0 => ?_)
    refine write (fun h => storedWord 14 h (by decide) rfl) (fun h14 => ?_)
    refine write (fun h => storedWord 13 h (by decide) rfl) (fun h13 => ?_)
    refine write (fun h => storedWord 12 h (by decide) rfl) (fun h12 => ?_)
    refine write (fun h => storedWord 11 h (by decide) rfl) (fun h11 => ?_)
    refine write (fun h => storedWord 10 h (by decide) rfl) (fun h10 => ?_)
    refine write (fun h => storedWord 9 h (by decide) rfl) (fun h9 => ?_)
    refine write (fun h => storedWord 8 h (by decide) rfl) (fun h8 => ?_)
    refine write ?_ (fun tag => ?_)
    · intro e
      rcases (show i = 120 ∨ i = 121 by omega) with rfl | rfl <;> rfl
    refine write (fun h => hashByte h (by decide) hi) (fun a => ?_)
    refine write (fun h => hashByte h (by decide) hi) (fun b => ?_)
    refine write (fun h => hashByte h (by decide) hi) (fun c => ?_)
    refine write (fun h => hashByte h (by decide) hi) (fun d => ?_)
    omega

theorem billLayout (old : Slot) (v w : Word) (i : Nat) (hi : i < 154) :
    maintenance old v w i = if (24 ≤ i ∧ i < 64) ∨ 122 ≤ i then old i
      else Encoding.field (monthRow v w) (stale old) i := by
  split
  · simp (disch := omega) only [maintenance,setBytes,if_neg]
  · dsimp only [maintenance]
    refine write (fun h => storedWord 2 h (by decide) rfl) (fun h2 => ?_)
    refine write (fun h => storedWord 1 h (by decide) rfl) (fun h1 => ?_)
    refine write (fun h => storedWord 0 h (by decide) rfl) (fun h0 => ?_)
    refine write (fun h => storedWord 14 h (by decide) rfl) (fun h14 => ?_)
    refine write (fun h => storedWord 13 h (by decide) rfl) (fun h13 => ?_)
    refine write (fun h => storedWord 12 h (by decide) rfl) (fun h12 => ?_)
    refine write (fun h => storedWord 11 h (by decide) rfl) (fun h11 => ?_)
    refine write (fun h => storedWord 10 h (by decide) rfl) (fun h10 => ?_)
    refine write (fun h => storedWord 9 h (by decide) rfl) (fun h9 => ?_)
    refine write (fun h => storedWord 8 h (by decide) rfl) (fun h8 => ?_)
    refine write ?_ (fun tag => ?_)
    · intro e
      rcases (show i = 120 ∨ i = 121 by omega) with rfl | rfl <;> rfl
    omega

theorem paymentTail (old : Slot) (n f : Word) (i : Nat) (h : 154 ≤ i) :
    payment old n f i = old i := by
  simp (disch := omega) only [payment,setBytes,if_neg]

theorem maintenanceTail (old : Slot) (v w : Word) (i : Nat) (h : 154 ≤ i) :
    maintenance old v w i = old i := by
  simp (disch := omega) only [maintenance,setBytes,if_neg]

private theorem staleWord (s : Slot) (i p : Nat) (lo : p ≤ i) (hi : i < p+8)
    (atWord : i/8 = p/8) (align : p%8 = 0) :
    s i = lane (pack s p 8) (i%8) := by
  rw [lane, unpack s p 8 (i%8) (by omega), show p + i%8 = i by omega]

theorem paymentBytes (old : Slot) (n f : Word) : Encodes (payment old n f) (feeRow n f) := by
  refine ⟨stale old, ?_⟩
  intro i hi
  rw [payLayout _ _ _ i hi]
  split
  · rw [Encoding.field,if_pos (by omega),show i/8 = 1 by omega]
    exact staleWord old i 8 (by omega) (by omega) (by omega) rfl
  · rfl

theorem billBytes (old : Slot) (v w : Word) :
    Encodes (maintenance old v w) (monthRow v w) := by
  refine ⟨stale old, ?_⟩
  intro i hi
  rw [billLayout _ _ _ i hi]
  split
  · rename_i absent
    rcases absent with assess | hash
    · rw [Encoding.field,if_pos (by omega)]
      have pos : i/8 = 3 ∨ i/8 = 4 ∨ i/8 = 5 ∨ i/8 = 6 ∨ i/8 = 7 := by omega
      rcases pos with j|j|j|j|j <;> rw [j]
      · exact staleWord old i 24 (by omega) (by omega) (by omega) rfl
      · exact staleWord old i 32 (by omega) (by omega) (by omega) rfl
      · exact staleWord old i 40 (by omega) (by omega) (by omega) rfl
      · exact staleWord old i 48 (by omega) (by omega) (by omega) rfl
      · exact staleWord old i 56 (by omega) (by omega) (by omega) rfl
    · rw [Encoding.field,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      have eq := unpack old 122 32 (i-122) (by omega)
      rw [show 122 + (i-122) = i by omega] at eq
      exact eq.symm
  · rfl

#print axioms payLayout
#print axioms billLayout
#print axioms paymentTail
#print axioms maintenanceTail
#print axioms paymentBytes
#print axioms billBytes
#print axioms projected

end NiuePay.A64.Deferred.Capture.Projection.Refill
