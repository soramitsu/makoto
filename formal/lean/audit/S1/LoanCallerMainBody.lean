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

def tail (s : Schema.Span) : Schema.Stmt := ⟨.Return none,0,s⟩

def definition (whole last : Schema.Span) : Schema.Func :=
  ⟨⟨"main","main"⟩,false,false,false,false,[],[],.Unit,[],[],[],none,[],[],some [tail last],none,false,whole⟩

/-- Preserve the source locations. Everything else is fixed by the
private, non-test, effect-free, argument-free unit entry convention. -/
def recognize : Schema.Func → Option (Schema.Span × Schema.Span)
  | ⟨name,false,false,false,false,[],[],.Unit,[],[],[],none,[],[],some [⟨.Return none,0,s⟩],
       none,false,t⟩ =>
    if name = ⟨"main","main"⟩ then some (t,s) else none
  | _ => none

theorem exactFunction {f : Schema.Func} {whole last : Schema.Span}
    (ok : recognize f = some (whole,last)) : f = definition whole last := by
  unfold recognize at ok
  split at ok
  · split at ok
    · rename_i name
      cases name
      cases Option.some.inj ok
      rfl
    · contradiction
  · contradiction

def select (p : Schema.Program) : Option (Schema.Span × Schema.Span) := do
  guard (p.entry = some 11 ∧ p.fns.length = 12)
  recognize (← p.fns[11]?)

variable {p : Schema.Program} {whole last : Schema.Span}

theorem identified (ok : select p = some (whole,last)) :
    p.entry = some 11 ∧ p.fns.length = 12 ∧ p.fns[11]? = some (definition whole last) := by
  simp only [select,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,checked,f,atFn,h⟩ := ok
  have yes : p.entry = some 11 ∧ p.fns.length = 12 := by
    by_cases bad : p.entry = some 11 ∧ p.fns.length = 12
    · exact bad
    simp [guard,bad] at checked
  exact ⟨yes.1,yes.2,atFn.trans (congrArg some (exactFunction h))⟩

def NoCalls (p : Schema.Program) (f : Schema.Func) (s : Schema.Span) :=
  f.body = some [tail s] ∧ MixedEntry.UnitReturn [tail s] ∧
  CoreVC.Native.Entry.program f = some [.finish] ∧
  CoreVC.Native.Entry.scan p f [.finish] [] = some () ∧
  CoreVC.Native.Entry.Complete p f [.finish] (Bridge.initial []) ∧
  MixedEntry.Stable p f [tail s] [.finish] 0 (Bridge.initial []) [] ∧
  (∀ t, MixedEntry.Finishes p f [tail s] t ↔ t = Bridge.initial []) ∧
  (∀ es, MixedEntry.Trace p f [.finish] es ↔ es = [])

theorem returns (p : Schema.Program) (whole last : Schema.Span) :
    NoCalls p (definition whole last) last := by
  have stable : MixedEntry.Stable p (definition whole last) [tail last] [.finish]
      0 (Bridge.initial []) [] := by
    intro m _ enough _ _
    cases m
    · omega
    · exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  refine ⟨rfl,⟨tail last,rfl,rfl⟩,rfl,rfl,?_,stable,MixedEntry.unique stable⟩
  refine ⟨Bridge.initial [],[],?_,?_,?_⟩
  · intro i x found
    simp [Bridge.initial] at found
  · simp
  · intro t es
    constructor
    · intro run
      cases run
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact .finish _

#print axioms identified
#print axioms returns
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
