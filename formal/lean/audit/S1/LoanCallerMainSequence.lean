import LoanCallerBorrow

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/-- Removing count and step from the procedure table changes the
entry index from 11 to 9. The projected entry also has no commands. -/
def blank : Frame := fun _ => none
def target := Makoto.S1.Loans.Nested.Borrow.Example.main

def ProjectedEntry (p : Schema.Program) :=
  ∃ g, graph p = some g ∧ g.entry = some 9 ∧
    let d := g.env Sequence.Demo.rank
    d.lookup 9 = some target ∧ d.code 9 = .done [] ∧
    Starts d.toWorld target blank ∧ Sequence.Conclusion d 9 target blank ∧
    (∀ n o, Sequence.simulate d o (n+1) 9 blank = some blank) ∧
    ∀ s, Sequence.Final d 9 target blank s → s = blank

theorem projectedEntry {p : Schema.Program} (ok : Borrower.Execution p) : ProjectedEntry p := by
  obtain ⟨g,projected,rfl,_,all⟩ := ok
  have start : Starts (Sequence.Demo.atIndex 1).toWorld target blank := by
    constructor
    · intro i ty v _ h
      contradiction
    · intro i h
      contradiction
    · exact fun _ _ => rfl
    · intro i h
      contradiction
  have seen : (Sequence.Demo.atIndex 1).lookup 9 = some target := by rfl
  refine ⟨_,projected,rfl,seen,rfl,start,all.2.2 _ _ seen _ start,fun _ _ => rfl,?_⟩
  intro s done
  have exactRun := done.replay seen Sequence.ordinary
    (Nat.lt_succ_self (Sequence.Demo.atIndex 1 |>.rank 9))
  exact Option.some.inj exactRun.symm

#print axioms projectedEntry
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
