import LoanLoopsCoverage

/-! One executable judgment on canonical Core octets. It retains
the original clauses, their sites and the decoded control candidate. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open NativeProof Windows CoreVC.Native.Verify

structure Report where
  shape : Recognize.Shape
  entries : List Entry

def verify (p : Schema.Program) : Option Report := do
  let a ← Recognize.recognize p
  return ⟨a,← inspect p a⟩

def checkTree (b : CoreBytes.Bytes) (tree : CoreJson.J) : Option Report :=
  if CoreBytes.encode 256 tree = some b then (Schema.decode tree).bind verify else none

def readBytes (xs : List UInt8) :=
  (parse 256 xs).bind (checkTree (packBytes xs))

structure Sound (p : Schema.Program) (r : Report) : Prop where
  shape : Recognize.Verified p r.shape
  assertions : ∃ f body, Source p r.shape r.entries f body ∧
    Measured p r.shape r.entries f body ∧ Covers p r.shape r.entries body

def Bound (b : CoreBytes.Bytes) (r : Report) : Prop :=
  ∃ p : Schema.Program, (∀ q, CoreBytes.Projected b Schema.decode q ↔ q = p) ∧
    verify p = some r ∧ ∀ q, CoreBytes.Projected b Schema.decode q → Sound q r

variable {p : Schema.Program} {r : Report} {b : CoreBytes.Bytes} {tree : CoreJson.J}

theorem verify_iff : verify p = some r ↔ Recognize.recognize p = some r.shape ∧
    inspect p r.shape = some r.entries := by
  rcases r with ⟨a,ds⟩
  simp [verify,Option.bind_eq_some_iff]

theorem sound (ok : verify p = some r) : Sound p r := by
  obtain ⟨shape,read⟩ := verify_iff.mp ok
  obtain ⟨f,body,written⟩ := source read
  have earlier := Recognize.sound shape
  have proof := measured shape written
  exact ⟨earlier,f,body,written,proof,all_ranks earlier.2.1 proof⟩

theorem tree_iff : checkTree b tree = some r ↔ CoreBytes.encode 256 tree = some b ∧
    ∃ p, Schema.decode tree = some p ∧ verify p = some r := by
  by_cases h : CoreBytes.encode 256 tree = some b <;> simp [checkTree,h,Option.bind_eq_some_iff]

theorem certified (ok : checkTree b tree = some r) : Bound b r := by
  obtain ⟨encoded,p,decoded,yes⟩ := tree_iff.mp ok
  have unique : CoreBytes.Projected b Schema.decode p := ⟨256,tree,encoded,decoded⟩
  refine ⟨p,fun q => ⟨fun h => h.unique unique,fun h => h.symm ▸ unique⟩,yes,?_⟩
  intro q same
  cases unique.unique same
  exact sound yes

theorem bytes {xs : List UInt8} (ok : readBytes xs = some r) : Bound (packBytes xs) r := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  exact certified h

theorem refines {xs : List UInt8} (ok : readBytes xs = some r) :
    Recognize.readBytes xs = some r.shape := by
  obtain ⟨t,parse,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨encoded,p,decoded,yes⟩ := tree_iff.mp h
  exact Option.bind_eq_some_iff.mpr
    ⟨t,parse,Recognize.tree_iff.mpr ⟨encoded,p,decoded,(verify_iff.mp yes).1⟩⟩

#print axioms sound
#print axioms bytes
#print axioms refines
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
