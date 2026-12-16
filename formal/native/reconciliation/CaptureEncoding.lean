import CaptureLoop
import CaptureHeader

/-!
A concrete memory witness for any list of receipts. The measured
stores cover the first 154 bytes of each 160-byte slot. The last
six bytes keep their previous contents. Unused option payloads can
vary between rows. No Rust source operation reads uninitialized data
in this definition, which models physical bytes.
-/
namespace NiuePay.A64.Deferred.Capture.Encoding
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Unused where
  time : Word
  assessment : Assessment
  hash : BitVec 256

abbrev Fill := Nat → Unused

def slot (r : Receipt) (u : Unused) : Nat → Word
  | 0 => if r.effective.isSome then 1 else 0
  | 1 => r.effective.getD u.time
  | 2 => if r.assessment.isSome then 1 else 0
  | 3 => (r.assessment.getD u.assessment).account
  | 4 => (r.assessment.getD u.assessment).month
  | 5 => (r.assessment.getD u.assessment).revision
  | 6 => (r.assessment.getD u.assessment).qualifying
  | 7 => (r.assessment.getD u.assessment).fee
  | 8 => r.account
  | 9 => r.month
  | 10 => r.revision
  | 11 => r.scheduled
  | 12 => r.collected
  | 13 => r.waived
  | _ => r.count

def field (r : Receipt) (u : Unused) (i : Nat) : Byte :=
  if i < 120 then lane (slot r u (i/8)) (i%8)
  else if i = 120 then match r.kind with | .maintenance => 0 | .payment => 1
  else if i = 121 then if r.hash.isSome then 1 else 0
  else (r.hash.getD u.hash).extractLsb' (8*(i-122)) 8

def write (old : Memory) (p : Word) (rs : List Receipt) (fill : Fill) : Memory := fun q =>
  let d := q.toNat - p.toNat
  if p.toNat ≤ q.toNat ∧ d%160 < 154 then
    match rs[d/160]? with
    | some r => some (field r (fill (d/160)) (d%160))
    | none => old q
  else old q

variable {rs : List Receipt} {old : Memory} {p : Word} {fill : Fill}
  {k : Nat} {r : Receipt} {u : Unused} {m : Memory}

theorem outside {q : Word} (miss : ¬(Region.mk p (rs.length*160)).contains q) :
    write old p rs fill q = old q := by
  unfold write
  dsimp only
  split
  · change ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + rs.length*160) at miss
    rw [List.getElem?_eq_none (by omega : rs.length ≤ (q.toNat-p.toNat)/160)]
  · rfl

theorem atOffset (fit : p.toNat + rs.length*160 < 2^64)
    (found : rs[k]? = some r) (i : Nat) (hi : i < 160) :
    let q := offset (offset p (k*160)) i
    write old p rs fill q = if i < 154 then some (field r (fill k) i) else old q := by
  have lt : k < rs.length := (List.getElem?_eq_some_iff.mp found).choose
  have a := position (addr := p) (k := k*160) (by omega)
  have addr : (offset (offset p (k*160)) i).toNat = p.toNat + k*160 + i := by
    rw [position (by omega), a]
  dsimp only [write]
  rw [addr, show (p.toNat + k*160 + i - p.toNat)%160 = i by omega,
      show (p.toNat + k*160 + i - p.toNat)/160 = k by omega, found]
  simp only [show p.toNat ≤ p.toNat + k*160 + i by omega, true_and]

def Bytes (m : Memory) (p : Word) (r : Receipt) (u : Unused) :=
  ∀ i, i < 154 → m (offset p i) = some (field r u i)

theorem getSlot (h : Bytes m p r u) (j : Nat) (hj : j < 15) :
    read64 m (offset p (j*8)) = some (slot r u j) := by
  apply littleEndian
  intro i hi
  have addr : offset (offset p (j*8)) i = offset p (j*8+i) := by
    rw [offset, offset, offset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [addr, h _ (by omega), field, if_pos (by omega : j*8+i < 120),
      show (j*8+i)/8 = j by omega, show (j*8+i)%8 = i by omega]

private def marker (flag : Bool) : Word := if flag then 1 else 0

private theorem tag : ∀ b : Bool,
    lane (marker b) 3 ++ lane (marker b) 2 ++ lane (marker b) 1 ++ lane (marker b) 0 =
      (if b then (1 : BitVec 32) else 0) := by decide

theorem readable (h : Bytes m p r u) : AtReceipt m p r := by
  refine ⟨?_, getSlot h 11 (by decide), getSlot h 12 (by decide), getSlot h 13 (by decide),
    getSlot h 14 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (by decide)]
    unfold field
    cases r.kind <;> rfl
  · rw [h _ (by decide)]
    unfold field
    cases r.hash.isSome <;> rfl
  · rw [h _ (by decide)]
    simp only [field, slot, show 0 < 120 by decide, if_true]
    cases r.effective.isSome <;> rfl
  · rw [readTag, h 16 (by decide), h 17 (by decide), h 18 (by decide), h 19 (by decide)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change some (field r u 19 ++ field r u 18 ++ field r u 17 ++ field r u 16) =
      some (if r.assessment.isSome then (1 : BitVec 32) else 0)
    exact congrArg some (tag r.assessment.isSome)
  · refine ⟨u.assessment.qualifying, u.assessment.fee, ?_⟩
    have c := getSlot h 6 (by decide)
    have f := getSlot h 7 (by decide)
    cases ha : r.assessment <;> simp only [slot, ha] at c f ⊢ <;> exact ⟨c,f⟩
  · intro a ha
    have ac := getSlot h 3 (by decide)
    have am := getSlot h 4 (by decide)
    have ar := getSlot h 5 (by decide)
    simp only [slot, ha] at ac am ar
    exact ⟨ac, getSlot h 8 (by decide), am, getSlot h 9 (by decide), ar, getSlot h 10 (by decide)⟩

theorem source (old : Memory) (fill : Fill) (fit : p.toNat + rs.length*160 < 2^64)
    (aligned : p.toNat % 8 = 0) : Source (write old p rs fill) p rs := by
  refine ⟨fit, aligned, ?_⟩
  intro k r found
  apply readable (u := fill k)
  intro i hi
  exact (atOffset (old := old) (fill := fill) fit found i (by omega)).trans (if_pos hi)

#print axioms outside
#print axioms atOffset
#print axioms getSlot
#print axioms readable
#print axioms source
end NiuePay.A64.Deferred.Capture.Encoding
