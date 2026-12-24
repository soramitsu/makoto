import LoanCallerMainBody
import LoanCallerMainSequence

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

abbrev Location := Schema.Span × Schema.Span

def inspect (label : String) (x : Stream) (doc tree : J) : Option (Report × Location) := do
  let r ← Borrower.inspect label x doc tree
  let p ← Schema.decode tree
  return (r,← select p)

def read (label : String) (x : Stream) : Option (Report × Location) := do
  let doc ← CoreVC.Native.Verify.parse 64 x.ofuda
  let tree ← CoreVC.Native.Verify.parse 256 x.input.core
  inspect label x doc tree

def EmptyMain (p : Schema.Program) (s : Location) :=
  p.entry = some 11 ∧ p.fns.length = 12 ∧ p.fns[11]? = some (definition s.1 s.2) ∧
  NoCalls p (definition s.1 s.2) s.2 ∧ ProjectedEntry p

def Bound (label : String) (x : Stream) (report : Report) (s : Location) :=
  Borrower.Bound label x report ∧
    ∃ p, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p ∧
      ∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q →
        q = p ∧ EmptyMain q s

variable {label : String} {x : Stream} {doc tree : J} {report : Report} {loc : Location}

theorem inspect_iff : inspect label x doc tree = some (report,loc) ↔
    Borrower.inspect label x doc tree = some report ∧
    ∃ p, Schema.decode tree = some p ∧ select p = some loc := by
  simp only [inspect,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨r,a,p,d,s,h,rfl,rfl⟩
    exact ⟨a,p,d,h⟩
  · rintro ⟨a,p,d,h⟩
    exact ⟨_,a,p,d,_,h,rfl,rfl⟩

theorem read_iff : read label x = some (report,loc) ↔
    ∃ doc tree, CoreVC.Native.Verify.parse 64 x.ofuda = some doc ∧
      CoreVC.Native.Verify.parse 256 x.input.core = some tree ∧
      inspect label x doc tree = some (report,loc) := by
  simp only [read,bind,Option.bind_eq_some_iff]
  exact ⟨fun ⟨d,e,t,f,g⟩ => ⟨d,t,e,f,g⟩,fun ⟨d,t,e,f,g⟩ => ⟨d,e,t,f,g⟩⟩

theorem refines (ok : read label x = some (report,loc)) : Borrower.read label x = some report := by
  obtain ⟨d,t,e,f,g⟩ := read_iff.mp ok
  exact Borrower.read_iff.mpr ⟨d,t,e,f,(inspect_iff.mp g).1⟩

theorem original (ok : inspect label x doc tree = some (report,loc)) :
    Bound label x report loc := by
  obtain ⟨prior,p,decoded,chosen⟩ := inspect_iff.mp ok
  have all := Borrower.original prior
  refine ⟨all,?_⟩
  have old := (Borrower.inspect_iff.mp prior).1
  have baseline := (Step.inspect_iff.mp (Caller.inspect_iff.mp old).1).1
  obtain ⟨_,_,_,_,loops,_⟩ := Receipt.inspect_iff.mp baseline
  have projected : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p :=
    ⟨256,tree,(LoopCheck.tree_iff.mp loops).1,decoded⟩
  obtain ⟨_,_,_,_,_,_,_,valid⟩ := all
  have executed := (valid p projected).2.borrower
  refine ⟨p,projected,?_⟩
  intro q h
  cases projected.unique h
  obtain ⟨whole,last⟩ := loc
  obtain ⟨a,b,c⟩ := identified chosen
  exact ⟨rfl,a,b,c,returns _ _ _,projectedEntry executed⟩

theorem bytes (ok : read label x = some (report,loc)) : Bound label x report loc := by
  obtain ⟨_,_,_,_,inspected⟩ := read_iff.mp ok
  exact original inspected

#print axioms inspect_iff
#print axioms original
#print axioms bytes
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
