import RefillSlot

/-!
Field loads in the bounded caller's push_row. The input X1 and its
copy X20 address the same 160-byte slot. Interleaving the column
stores does not change these reads under the separation premise.
Both assessment amounts are loaded before selection, even when the
identity comparisons will be skipped. No hash payload is consumed.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
set_option format.width 200

private structure Access (width : Nat) where
  pc : Nat
  base : Nat
  dest : Nat
  disp : Nat

private def kind       : Access 1 := ⟨7,1,22,120⟩
private def scheduled  : Access 8 := ⟨16,20,22,88⟩
private def collected  : Access 8 := ⟨25,20,22,96⟩
private def waived     : Access 8 := ⟨34,20,22,104⟩
private def count      : Access 8 := ⟨43,20,22,112⟩
private def assessment : Access 4 := ⟨52,20,21,16⟩
private def units      : Access 8 := ⟨53,20,8,48⟩
private def charge     : Access 8 := ⟨64,20,8,56⟩
private def aAccount   : Access 8 := ⟨76,20,8,24⟩
private def account    : Access 8 := ⟨77,20,9,64⟩
private def aMonth     : Access 8 := ⟨80,20,8,32⟩
private def month      : Access 8 := ⟨81,20,9,72⟩
private def aRevision  : Access 8 := ⟨84,20,8,40⟩
private def revision   : Access 8 := ⟨85,20,9,80⟩
private def hashTag    : Access 1 := ⟨86,20,10,121⟩
private def timeTag    : Access 1 := ⟨87,20,11,0⟩
private def lateHash   : Access 1 := ⟨123,20,9,121⟩
private def lateTime   : Access 1 := ⟨125,20,9,0⟩

private def Access.entry {w : Nat} (a : Access w) :=
  let op := if w = 1 then 0x39400000 else if w = 4 then 0xb9400000 else 0xf9400000
  (a.pc, op + (a.disp/w)*1024 + a.base*32 + a.dest,
    a.disp % w == 0 && a.disp + w ≤ 122 && (a.base == 1 || a.base == 20))

private def reads := [
  kind.entry, scheduled.entry, collected.entry, waived.entry, count.entry,
  assessment.entry, units.entry, charge.entry, aAccount.entry, account.entry,
  aMonth.entry, month.entry, aRevision.entry, revision.entry, hashTag.entry,
  timeTag.entry, lateHash.entry, lateTime.entry]

def fieldWords : List (Nat × Nat) := reads.map fun a => (a.1,a.2.1)

theorem offsets :
    reads.all (fun a => a.2.2) = true ∧
    fieldWords.map Prod.fst = [7,16,25,34,43,52,53,64,76,77,80,81,84,85,86,87,123,125] :=
  by decide +kernel

private abbrev Small := BitVec 32

private def Access.byte (a : Access 1) (m : Memory) (p : Word) := m (offset p a.disp)
private def Access.word (a : Access 8) (m : Memory) (p : Word) := read64 m (offset p a.disp)

private def Access.tag (a : Access 4) (m : Memory) (p : Word) : Option Small := do
  let b0 ← m (offset p a.disp)
  let b1 ← m (offset p (a.disp+1))
  let b2 ← m (offset p (a.disp+2))
  let b3 ← m (offset p (a.disp+3))
  return b3 ++ b2 ++ b1 ++ b0

private def select (w21 : Small) (x8 : Word) : Word := if w21 ≠ 0 then x8 else 0

private def shortBits (w8 : Small) (hash time : Byte) : Byte :=
  let w8 := w8 ||| hash.setWidth 32
  let w20 := w8 ||| (time.setWidth 32 <<< 2)
  w20.setWidth 8

private def longBits (same : Bool) (hash time : Byte) : Byte :=
  let w10 := hash.setWidth 32 ||| (time.setWidth 32 <<< 2)
  let w8 : Small := if same then 8 else 0
  let w8 := w10 ||| w8
  let w20 := w8 ||| 2
  w20.setWidth 8

private def short (m : Memory) (p : Word) (w8 : Small) : Option Byte := do
  let hash ← lateHash.byte m p
  let time ← lateTime.byte m p
  return shortBits w8 hash time

private def ladder (m : Memory) (p : Word) (w21 : Small) : Option Byte := do
  if w21 = 0 then return ← short m p 0
  let x8 ← aAccount.word m p
  let x9 ← account.word m p
  if x8 ≠ x9 then return ← short m p 2
  let x8 ← aMonth.word m p
  let x9 ← month.word m p
  if x8 ≠ x9 then return ← short m p 2
  let x8 ← aRevision.word m p
  let x9 ← revision.word m p
  let hash ← hashTag.byte m p
  let time ← timeTag.byte m p
  return longBits (decide (x8 = x9)) hash time

def fields (m : Memory) (p : Word) : Option Row := do
  let k ← kind.byte m p
  let s ← scheduled.word m p
  let c ← collected.word m p
  let w ← waived.word m p
  let n ← count.word m p
  let w21 ← assessment.tag m p
  let x8 ← units.word m p
  let ac := select w21 x8
  let x8 ← charge.word m p
  let af := select w21 x8
  let f ← ladder m p w21
  return ⟨k,s,c,w,n,ac,af,f⟩

private def bit (b : Bool) : Byte := if b then 1 else 0
private def tag (b : Bool) : Small := if b then 1 else 0

private theorem weights : ∀ (h t : Bool),
    shortBits 0 (bit h) (bit t) = BitVec.ofNat 8 (h.toNat + 2*0 + 4*t.toNat + 8*0) ∧
    shortBits 2 (bit h) (bit t) = BitVec.ofNat 8 (h.toNat + 2*1 + 4*t.toNat + 8*0) ∧
    ∀ (b : Bool), longBits b (bit h) (bit t) =
      BitVec.ofNat 8 (h.toNat + 2*1 + 4*t.toNat + 8*b.toNat) := by decide +kernel

variable {m : Memory} {p : Word} {r : Receipt}

/-- Completed pushes must have been able to read both amount words.
The condition holds for the missing-assessment case too. -/
theorem payload {row : Row} (done : fields m p = some row) :
    ∃ n f, read64 m (offset p 48) = some n ∧ read64 m (offset p 56) = some f := by
  simp only [fields,Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,n,hn,f,hf,_⟩ := done
  exact ⟨n,f,hn,hf⟩

/-- When W21 is zero only the two presence bytes feed the flags.
The account, month and revision comparisons can be skipped even
if their inputs cannot be read. -/
theorem absence (missing : readTag m p = some 0) :
    fields m p = (do
      let k ← m (offset p 120)
      let s ← read64 m (offset p 88)
      let c ← read64 m (offset p 96)
      let w ← read64 m (offset p 104)
      let n ← read64 m (offset p 112)
      let _ ← read64 m (offset p 48)
      let _ ← read64 m (offset p 56)
      let hash ← m (offset p 121)
      let time ← m (offset p 0)
      return ⟨k,s,c,w,n,0,0,hash ||| (time <<< 2)⟩) := by
  have tag0 : assessment.tag m p = some 0 := missing
  have skip : ladder m p 0 = short m p 0 := by simp [ladder]
  have flags8 (a b : Byte) : shortBits 0 a b = a ||| (b <<< 2) := by
    unfold shortBits
    simp +decide
  simp only [fields,tag0,Option.bind_eq_bind,Option.bind_some,skip,short,select,ne_eq,not_true_eq_false,
    if_false,flags8,Option.bind_assoc]
  rfl

private theorem flags (h : AtReceipt m p r) :
    let same := match r.assessment with
      | none => false
      | some a => decide (a.account = r.account ∧ a.month = r.month ∧ a.revision = r.revision)
    ladder m p (tag r.assessment.isSome) = some (BitVec.ofNat 8
      (r.hash.isSome.toNat + 2*r.assessment.isSome.toNat + 4*r.effective.isSome.toNat + 8*same.toNat)) := by
  have hash : m (offset p 121) = some (bit r.hash.isSome) := h.hash
  have time : m (offset p 0) = some (bit r.effective.isSome) := h.effective
  obtain ⟨absent, mismatch, rev⟩ := weights r.hash.isSome r.effective.isSome
  simp at absent mismatch
  have early (w : Small) : short m p w = some (shortBits w (bit r.hash.isSome) (bit r.effective.isSome)) := by
    simp [short, Access.byte, lateHash, lateTime, hash, time]
  cases ha : r.assessment with
  | none => simp [ladder,tag,early,absent]
  | some a =>
    obtain ⟨k,k',b,b',v,v'⟩ := h.fields a ha
    simp only [ladder,tag,Option.isSome_some,if_true,show (1 : Small) ≠ 0 by decide,if_false,
      Access.word,aAccount,account,aMonth,month,aRevision,revision,k,k',b,b',v,v',
      Access.byte,hashTag,timeTag,hash,time,early,Option.bind_eq_bind,Option.bind_some]
    by_cases sameAccount : a.account = r.account
    · by_cases sameMonth : a.month = r.month
      · simp [sameAccount,sameMonth,rev]
      · simp [sameAccount,sameMonth,mismatch]
    · simp [sameAccount,mismatch]

theorem fieldsEq (h : AtReceipt m p r) : fields m p = some (project r) := by
  have k : m (offset p 120) = some (match r.kind with | .maintenance => 0 | .payment => 1) := by
    rw [h.kind]
    cases r.kind <;> rfl
  have d : assessment.tag m p = some (tag r.assessment.isSome) := h.tag
  obtain ⟨n,f,ac,af⟩ := h.payload
  have bits := flags h
  simp only [fields,project,Access.byte,Access.word,kind,scheduled,collected,waived,count,
    units,charge,k,h.scheduled,h.collected,h.waived,h.count,d,ac,af,bits,Option.bind_eq_bind,Option.bind_some]
  cases ha : r.assessment <;> simp [select,tag] <;> cases r.kind <;> rfl

theorem fromSlot {old : Refill.Slot} (h : Refill.Encodes old r)
    (p : Word) (fit : p.toNat + 160 < 2^64) :
    fields (Refill.view old p) p = some (project r) := by
  obtain ⟨u, data⟩ := h
  apply fieldsEq
  apply Encoding.readable (u := u)
  intro i hi
  rw [Refill.view,position (by omega),if_pos (by omega),Nat.add_sub_cancel_left,data i hi]

#print axioms offsets
#print axioms payload
#print axioms absence
#print axioms fieldsEq
#print axioms fromSlot
end NiuePay.A64.Deferred.Capture.Projection.Pusher
