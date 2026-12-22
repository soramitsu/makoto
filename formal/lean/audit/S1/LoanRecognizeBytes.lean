import LoanRecognizeCases

/-! Release octets are accepted only after full JSON parsing, canonical
re-encoding, schema decoding and successful recognition of the result. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
open Control Steps
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open NativeProof Windows CoreVC.Native.Verify

def checkTree (b : CoreBytes.Bytes) (tree : CoreJson.J) : Option Shape :=
  if CoreBytes.encode 256 tree = some b then (Schema.decode tree).bind recognize else none

def readBytes (raw : List UInt8) :=
  (parse 256 raw).bind (checkTree (packBytes raw))

def Bound (b : CoreBytes.Bytes) (a : Shape) : Prop :=
  ∃ p : Schema.Program,
    (∀ q, CoreBytes.Projected b Schema.decode q ↔ q = p) ∧
    recognize p = some a ∧ ∀ q, CoreBytes.Projected b Schema.decode q → Verified q a

variable {b : CoreBytes.Bytes} {tree : CoreJson.J} {a : Shape} {raw : List UInt8}

theorem tree_iff :
    checkTree b tree = some a ↔
    CoreBytes.encode 256 tree = some b ∧
      ∃ p, Schema.decode tree = some p ∧ recognize p = some a := by
  by_cases h : CoreBytes.encode 256 tree = some b
  · simp [checkTree,h,Option.bind_eq_some_iff]
  · simp [checkTree,h]

theorem checked (ok : checkTree b tree = some a) : Bound b a := by
  obtain ⟨encoded,p,decoded,accepted⟩ := tree_iff.mp ok
  have source : CoreBytes.Projected b Schema.decode p := ⟨256,tree,encoded,decoded⟩
  have shape := sound accepted
  have rules := (recognize_iff p a).mp accepted
  refine ⟨p,fun q => ⟨fun eq => eq.unique source,fun eq => eq.symm ▸ source⟩,accepted,?_⟩
  intro q projection
  have runs := fun (n : Nat) (fit : n ≤ 255) (r : Steps.Input) =>
    Infer.from_bytes source rules.2.1 rules.2.2.2 fit r q projection
  cases source.unique projection
  exact ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,runs⟩

theorem bytes (ok : readBytes raw = some a) : Bound (packBytes raw) a := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  exact checked h

theorem unique {xs ys : List UInt8}
    (first : checkTree (packBytes xs) tree = some a)
    (second : checkTree (packBytes ys) tree = some a) : xs = ys :=
  injective (Option.some.inj ((tree_iff.mp first).1.symm.trans (tree_iff.mp second).1))

theorem older : checkTree Nested.bytes Nested.tree = some ⟨normal .innerLoop,2⟩ :=
  tree_iff.mpr ⟨Nested.encoded,program,Nested.decoded,earlier⟩

theorem newer : checkTree Release.bytes Release.tree = some ⟨normal Release.fragment,3⟩ :=
  tree_iff.mpr ⟨Release.encoded,Release.actual,Release.received,latest⟩

theorem two_releases : Bound Nested.bytes ⟨normal .innerLoop,2⟩ ∧
    Bound Release.bytes ⟨normal Release.fragment,3⟩ := ⟨checked older,checked newer⟩

#print axioms checked
#print axioms bytes
#print axioms two_releases
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize
