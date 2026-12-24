import LoanRecognizeReleaseRows

/-! One acceptance test ties the exact execution conclusion to one ordered
set of statements, canonical certificates and logical release identities.
Arithmetic proof search and verification are separate from this test. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Control Steps
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

structure Linked (label : String) (x : Stream) (m : Identity.Manifest) (cs : List Cert) : Prop where
  ofuda : CoreBytes.Projected (Identity.pack x.ofuda) ledger m
  matched : Matched label x m cs
  decoded : x.input.evidence.mapM EvidenceRead.read = some cs
  declarations : x.input.statements.map Prod.fst = names m
  receipts : x.input.evidence.map fileName = (names m).map some
  once : (x.input.statements.map Prod.fst).Nodup ∧ x.input.evidence.Nodup
  rows : ∀ i, i < m.rows.length → Position x m cs i

abbrev Released (label : String) (x : Stream) (a : Shape) :=
  (∃ m cs, Linked label x m cs) ∧ Bound (Identity.pack x.input.core) a

variable {label : String} {x y : Stream} {m h : Identity.Manifest}
  {cs ds : List Cert} {doc tree : J} {a b : Shape}

theorem anchored (yes : authenticate label x doc = some m) :
    ∃ certs, Linked label x m certs := by
  obtain ⟨encoded,decoded,certs,parsed,passed⟩ := authenticate_iff.mp yes
  obtain ⟨left,right⟩ := ids parsed passed
  exact ⟨certs,⟨64,doc,encoded,decoded⟩,passed,parsed,left,right,distinct parsed passed,
    position parsed passed⟩

theorem issued (ok : inspect label x doc tree = some a) : Released label x a := by
  obtain ⟨⟨_,yes⟩,body⟩ := inspect_iff.mp ok
  exact ⟨⟨_,anchored yes⟩,Recognize.checked body⟩

theorem sound (ok : read label x = some a) : Released label x a := by
  obtain ⟨_,_,_,_,accepted⟩ := read_iff.mp ok
  exact issued accepted

theorem realized (ok : Released label x a) :
    ∃ m cs p, Linked label x m cs ∧
      (∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q ↔ q = p) ∧
      recognize p = some a ∧ Verified p a ∧
      ∀ n : Nat, n ≤ 255 → ∀ r : Steps.Input, Frames.Complete p 9 a.fuel a.term a.count
        (argument n r.value) (Infer.Outcome p n r) := by
  obtain ⟨⟨m,certs,proof⟩,p,exactly,accepted,verified⟩ := ok
  have contract := verified p ((exactly p).mpr rfl)
  exact ⟨m,certs,p,proof,exactly,accepted,contract,contract.2.2.2.2⟩

theorem execution (ok : read label x = some a) :
    ∃ m cs p, Linked label x m cs ∧
      (∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q ↔ q = p) ∧
      recognize p = some a ∧ Verified p a ∧
      ∀ n : Nat, n ≤ 255 → ∀ r : Steps.Input, Frames.Complete p 9 a.fuel a.term a.count
        (argument n r.value) (Infer.Outcome p n r) :=
  realized (sound ok)

theorem unique (first : Linked label x m cs) (second : Linked label x h ds) :
    m = h ∧ cs = ds :=
  ⟨first.ofuda.unique second.ofuda,Option.some.inj (first.decoded.symm.trans second.decoded)⟩

/-- Different supplied statements or evidence for identical Ofuda bytes
must preserve all the following equalities. No hash injectivity is needed. -/
theorem aligned (first : Linked label x m cs) (second : Linked label y h ds)
    (same : x.ofuda = y.ofuda) :
    m = h ∧ x.input.statements.map Prod.fst = y.input.statements.map Prod.fst ∧
      x.input.evidence.map fileName = y.input.evidence.map fileName ∧
      Identity.computed x.input m = Identity.computed y.input m ∧
      x.input.evidence.map (Identity.hash "evidence") =
        y.input.evidence.map (Identity.hash "evidence") := by
  have old := first.ofuda
  rw [same] at old
  cases old.unique second.ofuda
  obtain ⟨_,_,_,_,_,goals,files,_⟩ := first.matched
  obtain ⟨_,_,_,_,_,other,rest,_⟩ := second.matched
  exact ⟨rfl,first.declarations.trans second.declarations.symm,
    first.receipts.trans second.receipts.symm,goals.trans other.symm,files.trans rest.symm⟩

theorem wrongLabel (bad : Identity.hash "ofuda" x.ofuda ≠ some label) : read label x = none := by
  cases got : read label x with
  | none => rfl
  | some a => obtain ⟨_,_,ok⟩ := (sound got).1; exact (bad ok.matched.1).elim

theorem repeated (bad : ¬ (x.input.statements.map Prod.fst).Nodup ∨ ¬ x.input.evidence.Nodup) :
    read label x = none := by
  cases got : read label x with
  | none => rfl
  | some a =>
    obtain ⟨_,_,ok⟩ := (sound got).1
    exact (bad.elim (fun no => no ok.once.1) (fun no => no ok.once.2)).elim

theorem changed (ok : Released label x a) (same : x.ofuda = y.ofuda)
    (bad : x.input.statements.map Prod.fst ≠ y.input.statements.map Prod.fst ∨
      x.input.evidence.map fileName ≠ y.input.evidence.map fileName ∨
      x.input.evidence.map (Identity.hash "evidence") ≠
        y.input.evidence.map (Identity.hash "evidence")) :
    read label y = none := by
  cases got : read label y with
  | none => rfl
  | some b =>
    obtain ⟨_,_,left⟩ := ok.1
    obtain ⟨_,_,right⟩ := (sound got).1
    obtain ⟨_,declared,claims,_,files⟩ := aligned left right same
    rcases bad with no|no|no <;> contradiction

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
