import LoanRecognizeReleaseLatest

/-! Reject a reordering by ID, even without assuming that different
input bytes have different hashes. Concrete cross-release controls also
use the reduced Core and Ofuda tags of the actual files. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows Sequence.Certificates
open Sequence.Certificates.Link.Combined
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 131072

def flip {α : Type} : List α → List α
  | x::y::xs => y::x::xs
  | xs => xs

private theorem flipChanges {α β : Type} {f : α → β} {items : List α}
    (unique : (items.map f).Nodup) (two : 2 ≤ items.length) :
    items.map f ≠ (flip items).map f := by
  match items with
  | [] | [_] => simp at two
  | a::b::tail =>
    intro same
    have first : f a = f b := (List.cons.inj same).1
    simp [first] at unique

def shuffled (x : Stream) : Stream :=
  { x with input := { x.input with evidence := flip x.input.evidence } }

def reordered (x : Stream) : Stream :=
  { x with input := { x.input with statements := flip x.input.statements } }

variable {label : String} {x y : Stream} {a : Shape}

def receipts (label : String) (x : Stream) :=
  (CoreVC.Native.Verify.parse 64 x.ofuda).bind (authenticate label x)

/-- One may use the original standalone Core byte recognizer unchanged.
The release check adds exactly the ordered receipt requirement. -/
theorem separate :
    read label x = some a ↔
      (∃ m, receipts label x = some m) ∧ readBytes x.input.core = some a := by
  simp only [read_iff,inspect_iff,receipts,readBytes,Option.bind_eq_some_iff,samePack]
  constructor
  · rintro ⟨doc,tree,d,t,⟨m,h⟩,c⟩
    exact ⟨⟨m,doc,d,h⟩,tree,t,c⟩
  · rintro ⟨⟨m,doc,d,h⟩,tree,t,c⟩
    exact ⟨doc,tree,d,t,⟨m,h⟩,c⟩

theorem shuffle (ok : Released label x a) (two : 2 ≤ x.input.evidence.length) :
    read label (shuffled x) = none := by
  apply changed (y := shuffled x) ok rfl
  obtain ⟨⟨m,cs,h⟩,_⟩ := ok
  have unique : (x.input.evidence.map fileName).Nodup := by
    rw [h.receipts,←h.declarations,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun p eq => p (Option.some.inj eq)) h.once.1
  exact .inr (.inl (flipChanges unique two))

theorem reorder (ok : Released label x a) (two : 2 ≤ x.input.statements.length) :
    read label (reordered x) = none := by
  apply changed (y := reordered x) ok rfl
  obtain ⟨⟨_,_,h⟩,_⟩ := ok
  exact .inl (flipChanges h.once.1 two)

theorem disjoint (ok : Released label x a) (same : x.ofuda = y.ofuda)
    (different : Identity.hash "core" x.input.core ≠ Identity.hash "core" y.input.core ∨
      Identity.hash "prelude" x.input.prelude ≠ Identity.hash "prelude" y.input.prelude ∨
      Identity.hash "definitions" x.input.definitions ≠ Identity.hash "definitions" y.input.definitions) :
    read label y = none := by
  cases result : read label y with
  | none => rfl
  | some b =>
    obtain ⟨_,_,first⟩ := ok.1
    obtain ⟨_,_,second⟩ := (sound result).1
    cases (aligned first second same).1
    obtain ⟨_,core,defs,lib,_⟩ := first.matched
    obtain ⟨_,core',defs',lib',_⟩ := second.matched
    simp only [core,core',defs,defs',lib,lib',ne_eq,not_true_eq_false,or_self] at different

def replaceCore (x y : Stream) : Stream := {x with input := {x.input with core := y.input.core}}

theorem cross :
    read Second.packet.label (replaceCore first second) = none ∧
    read Third.packet.label (replaceCore second first) = none := by
  have unequal : Identity.hash "core" first.input.core ≠ Identity.hash "core" second.input.core := by
    rw [earlierMatch.2.1,latestMatch.2.1]
    decide +kernel
  exact ⟨disjoint (y := replaceCore first second) earlierIssued rfl (.inl unequal),
    disjoint (y := replaceCore second first) latestIssued rfl (.inl unequal.symm)⟩

theorem negative :
    read Second.packet.label (shuffled first) = none ∧
    read Second.packet.label (reordered first) = none ∧
    read Third.packet.label (shuffled second) = none ∧
    read Third.packet.label (reordered second) = none ∧
    read Third.packet.label first = none :=
  ⟨shuffle earlierIssued (by decide +kernel),reorder earlierIssued (by decide +kernel),
    shuffle latestIssued (by decide +kernel),reorder latestIssued (by decide +kernel),
    labelMismatch (by decide +kernel)⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
