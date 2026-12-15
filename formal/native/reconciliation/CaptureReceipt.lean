import ColumnMemory

/-!
One row of the measured Rust columns loop. The source projection takes
typed receipts. The second projection follows the AArch64 field loads,
conditional selects and short-circuit comparisons. The receipt layout
is a premise for this executable. Allocator behavior is separate.
-/
namespace NiuePay.A64.Deferred.Capture
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Kind where
  | maintenance
  | payment

structure Assessment where
  account : Word
  month : Word
  revision : Word
  qualifying : Word
  fee : Word

structure Receipt where
  account : Word
  kind : Kind
  month : Word
  revision : Word
  scheduled : Word
  collected : Word
  waived : Word
  count : Word
  hash : Option (BitVec 256)
  effective : Option Word
  assessment : Option Assessment

/-- The Rust push_row rule, with the four flag weights expressed as naturals. -/
def project (r : Receipt) : Row :=
  let kind := match r.kind with | .maintenance => 0 | .payment => 1
  let same := match r.assessment with
    | none => false
    | some a => decide (a.account = r.account ∧ a.month = r.month ∧ a.revision = r.revision)
  let flags := r.hash.isSome.toNat + 2 * r.assessment.isSome.toNat +
    4 * r.effective.isSome.toNat + 8 * same.toNat
  ⟨kind, r.scheduled, r.collected, r.waived, r.count,
    (r.assessment.map Assessment.qualifying).getD 0,
    (r.assessment.map Assessment.fee).getD 0, BitVec.ofNat 8 flags⟩

private abbrev Small := BitVec 32

private def discr (b : Bool) : Small := if b then 1 else 0
private def tagByte (b : Bool) : Byte := if b then 1 else 0
private def kindByte : Kind → Byte
  | .maintenance => 0
  | .payment => 1

private inductive Path where
  | absent
  | mismatch
  | revision (eq : Bool)

/-- The two exits from the comparison ladder build flags in different
orders. The final STRB keeps only the low byte of w24. -/
private def combine (h e : Byte) (path : Path) : Byte :=
  let hash := h.setWidth 32
  let time := e.setWidth 32
  let w24 : Small := match path with
    | .absent => (0 ||| hash) ||| (time <<< 2)
    | .mismatch => (2 ||| hash) ||| (time <<< 2)
    | .revision eq => ((hash ||| (time <<< 2)) ||| (if eq then 8 else 0)) ||| 2
  w24.setWidth 8

private def select (tag : Small) (value : Word) := if tag = 0 then 0 else value

private def compare (r : Receipt) (tag : Small) (a : Assessment) : Path :=
  if tag = 0 then .absent
  else if a.account ≠ r.account then .mismatch
  else if a.month ≠ r.month then .mismatch
  else .revision (decide (a.revision = r.revision))

/-- The two LDUR instructions at offsets 48 and 56 are unconditional.
Even when the assessment is absent, those words may contain any bits. -/
def withPayload (r : Receipt) (deadCount deadFee : Word) : Row :=
  let tag := discr r.assessment.isSome
  let a := r.assessment.getD ⟨0, 0, 0, deadCount, deadFee⟩
  ⟨kindByte r.kind, r.scheduled, r.collected, r.waived, r.count,
    select tag a.qualifying, select tag a.fee,
    combine (tagByte r.hash.isSome) (tagByte r.effective.isSome) (compare r tag a)⟩

def lifted (r : Receipt) : Row := withPayload r 0 0

private theorem flagLaw : ∀ (h e : Bool),
    combine (tagByte h) (tagByte e) .absent =
      BitVec.ofNat 8 (h.toNat + 2 * 0 + 4 * e.toNat + 8 * 0) ∧
    combine (tagByte h) (tagByte e) .mismatch =
      BitVec.ofNat 8 (h.toNat + 2 * 1 + 4 * e.toNat + 8 * 0) ∧
    ∀ (b : Bool), combine (tagByte h) (tagByte e) (.revision b) =
      BitVec.ofNat 8 (h.toNat + 2 * 1 + 4 * e.toNat + 8 * b.toNat) := by decide

theorem payloadEq (r : Receipt) (n f : Word) : withPayload r n f = project r := by
  obtain ⟨absent, mismatch, rev⟩ := flagLaw r.hash.isSome r.effective.isSome
  have kind : kindByte r.kind = (match r.kind with | .maintenance => 0 | .payment => 1) := by
    cases r.kind <;> rfl
  unfold withPayload project
  rw [kind]
  cases ha : r.assessment with
  | none =>
    simp only [Option.isSome_none, Option.getD_none, Option.map_none, compare, discr, select,
      Bool.false_eq_true, if_false, if_true, absent, Bool.toNat_false]
  | some a =>
    simp only [Option.isSome_some, Option.getD_some, Option.map_some, compare, discr, select,
      if_true, show (1 : Small) ≠ 0 by decide, if_false, Bool.toNat_true]
    by_cases account : a.account = r.account
    · by_cases month : a.month = r.month
      · by_cases revision : a.revision = r.revision <;> simp [account, month, revision, rev]
      · simp [month, account, mismatch]
    · simp [account, mismatch]

theorem liftedEq (r : Receipt) : lifted r = project r := payloadEq r 0 0

/-- The tag load at x23 minus 48 addresses four bytes. A missing byte
is an interpreter fault, just as for the unconditional payload loads. -/
def readTag (m : Memory) (p : Word) : Option (BitVec 32) := do
  let b0 ← m (offset p 16)
  let b1 ← m (offset p 17)
  let b2 ← m (offset p 18)
  let b3 ← m (offset p 19)
  return b3 ++ b2 ++ b1 ++ b0

/-- A 160-byte Rust receipt on the pinned build. The input memory
specifies the fields actually consumed. With no assessment, account
coordinates need no representation and payload words are arbitrary. -/
structure AtReceipt (m : Memory) (p : Word) (r : Receipt) : Prop where
  kind : m (offset p 120) = some (kindByte r.kind)
  scheduled : read64 m (offset p 88) = some r.scheduled
  collected : read64 m (offset p 96) = some r.collected
  waived : read64 m (offset p 104) = some r.waived
  count : read64 m (offset p 112) = some r.count
  hash : m (offset p 121) = some (tagByte r.hash.isSome)
  effective : m (offset p 0) = some (tagByte r.effective.isSome)
  tag : readTag m p = some (discr r.assessment.isSome)
  payload : ∃ (n f : Word),
    let a := r.assessment.getD ⟨0, 0, 0, n, f⟩
    read64 m (offset p 48) = some a.qualifying ∧ read64 m (offset p 56) = some a.fee
  fields : ∀ a, r.assessment = some a →
    read64 m (offset p 24) = some a.account ∧ read64 m (offset p 64) = some r.account ∧
    read64 m (offset p 32) = some a.month ∧ read64 m (offset p 72) = some r.month ∧
    read64 m (offset p 40) = some a.revision ∧ read64 m (offset p 80) = some r.revision

private def ladder (m : Memory) (p : Word) (w24 : Small) : Option Path := do
  if w24 = 0 then return .absent
  let x8 ← read64 m (offset p 24)
  let x9 ← read64 m (offset p 64)
  if x8 ≠ x9 then return .mismatch
  let x8 ← read64 m (offset p 32)
  let x9 ← read64 m (offset p 72)
  if x8 ≠ x9 then return .mismatch
  let x8 ← read64 m (offset p 40)
  let x9 ← read64 m (offset p 80)
  return .revision (decide (x8 = x9))

/-- x23 starts 64 bytes into the receipt. Offsets below are relative
to the start of that receipt. Both flag paths read the same two bytes. -/
def loadRow (m : Memory) (p : Word) : Option Row := do
  let k ← m (offset p 120)
  let s ← read64 m (offset p 88)
  let c ← read64 m (offset p 96)
  let w ← read64 m (offset p 104)
  let n ← read64 m (offset p 112)
  let w24 ← readTag m p
  let ac ← read64 m (offset p 48)
  let af ← read64 m (offset p 56)
  let how ← ladder m p w24
  let hash ← m (offset p 121)
  let time ← m (offset p 0)
  return ⟨k, s, c, w, n, select w24 ac, select w24 af, combine hash time how⟩

variable {m : Memory} {p : Word} {r : Receipt}

private theorem follows (h : AtReceipt m p r) (n f : Word) :
    let tag := discr r.assessment.isSome
    ladder m p tag = some (compare r tag (r.assessment.getD ⟨0, 0, 0, n, f⟩)) := by
  cases ha : r.assessment with
  | none => rfl
  | some a =>
    obtain ⟨k, k', b, b', rev, rev'⟩ := h.fields a ha
    by_cases account : a.account = r.account
    · by_cases month : a.month = r.month
      · simp [ladder, discr, compare, k, k', b, b', rev, rev', account, month]
      · simp [ladder, discr, compare, k, k', b, b', account, month]
    · simp [ladder, discr, compare, k, k', account]

theorem loaded (h : AtReceipt m p r) : loadRow m p = some (project r) := by
  obtain ⟨n, f, ac, af⟩ := h.payload
  have branch := follows h n f
  rw [← payloadEq r n f]
  simp only [loadRow, h.kind, h.scheduled, h.collected, h.waived, h.count, h.tag, ac, af,
    branch, h.hash, h.effective, Option.bind_eq_bind, Option.bind_some]
  rfl

#print axioms payloadEq
#print axioms liftedEq
#print axioms loaded
end NiuePay.A64.Deferred.Capture
