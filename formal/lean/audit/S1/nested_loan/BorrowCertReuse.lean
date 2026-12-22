import BorrowCertJudgment

/-! The same signed matrices and multipliers recur in the six releases.
The arithmetic portion of the acceptance proof can be shared. Decoding,
identity comparison, canonical byte equality and selection still concern
each supplied file individually. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
open NativeProof EvidenceReplay EvidenceSource FieldSlice

def run {G : Type} (R : Regenerate G) (g : G) (c : Cert) : Option Unit := do
  let bs ← regen R g c
  guard (!bs.isEmpty && bs.length == c.weights.length)
  guard ((bs.zip c.weights).all (fun (b,w) => MixedReceipt.invoke kernel 2048 b w))

theorem finish {G : Type} {R : Regenerate G} {g : G} {read : Bytes → Option Cert}
    {bytes : Bytes} {c : Cert} (decoded : read bytes = some c)
    (encoded : EvidenceWire.canonical c = some bytes) (ran : run R g c = some ()) :
    accept read EvidenceWire.canonical R (MixedReceipt.invoke kernel 2048)
      c.toExpected g bytes = some () := by
  have small : bytes.length ≤ byteLimit := by
    have valid := encoded
    simp only [EvidenceWire.canonical,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at valid
    obtain ⟨_,_,_,size,rfl⟩ := valid
    simpa [guard] using size
  simpa [accept,decoded,identityFields,matchesField,encoded,small,run,guard,bind,Option.bind] using ran

theorem runRebind {G : Type} {R : Regenerate G} {g : G} {c : Cert}
    (e : Expected) (ran : run R g c = some ()) :
    run R g { c with toExpected := e } = some () := by
  cases c
  exact ran

theorem leafAccepted {bytes : Bytes} {c : Cert} {leaf : Leaf}
    (decoded : EvidenceRead.read bytes = some c)
    (encoded : EvidenceWire.canonical c = some bytes)
    (selected : EvidencePreparation.select profile4 c.profile c.prepared = some .original)
    (ran : run route leaf c = some ()) :
    replay leaf c.toExpected bytes = some () := by
  apply finish _ encoded ran
  unfold original
  rw [decoded]
  simp [guard,selected]

def sliceRoute : Regenerate (Option (Nat × Branches)) where
  tree := fun _ _ _ => none
  pruned := fun _ _ => none
  components := fun _ _ => none
  leaf := fun sel prepared => do
    guard (sel = .direct)
    let (w,rs) ← prepared
    MixedReceipt.pack w rs

theorem sliceAccepted {bytes : Bytes} {c : Cert} {second : Bool}
    (decoded : EvidenceRead.read bytes = some c)
    (encoded : EvidenceWire.canonical c = some bytes)
    (selected : EvidencePreparation.select profile4 c.profile c.prepared = some .field_slice)
    (ran : run sliceRoute (some (5,Bounds.branches second 6)) c = some ()) :
    Receipt.replay second kernel c.toExpected bytes = some () := by
  unfold Receipt.replay MixedReceipt.replayPrepared
  rw [Receipt.chosen]
  apply finish _ encoded ran
  unfold Receipt.prepared
  rw [decoded]
  simp [guard,selected]


/- The byte-list lemma is the private argument in EvidenceRoundtrip,
restated locally to avoid expanding the indexing loop for every file. -/
private theorem bytes_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  let rec go (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    rw [ByteArray.toList.loop]
    split
    next h =>
      have hi : i < bs.data.toList.length := h
      have value : bs.get! i = bs.data.toList[i] := by
        cases bs with
        | mk a =>
          simp [ByteArray.get!,getElem!_pos (c := a) (i := i) h]
          rfl
      rw [go (i+1) (bs.get! i :: r), List.reverse_cons, List.append_assoc, List.singleton_append,
        value, List.getElem_cons_drop]
    next h =>
      have bound : bs.data.toList.length ≤ i := Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le bound]
  termination_by bs.size - i
  simpa [ByteArray.toList] using go 0 []


theorem canonicalOfData {c : Cert} {raw : Bytes}
    (size : raw.length ≤ EvidenceSource.byteLimit)
    (weights : c.weights.all (fun row => row.all (fun w => w.toNat < 2^63)) = true)
    (data : (EvidenceRoundtrip.text c).toUTF8.data.toList = raw) :
    EvidenceWire.canonical c = some raw := by
  rw [← bytes_toList,EvidenceRoundtrip.actual_bytes] at data
  simp [EvidenceWire.canonical,guard,weights,size,data]

theorem plainProfile : EvidencePreparation.select profile4 profile4 false = some .original :=
  by decide +kernel

theorem sliceProfile : EvidencePreparation.select profile4 fieldSlice true = some .field_slice :=
  by decide +kernel

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates
