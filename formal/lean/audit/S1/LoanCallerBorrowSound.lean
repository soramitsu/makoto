import LoanCallerBorrowLedger

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

/-- The checked bundle is the prefix of the files and identity records
from this table. Every ordinary check and both prepared checks are
retained as part of the result. -/
def Replayed (t : Index) :=
  ∃ e b, (t.certs.map Cert.toExpected).take 16 = Identity.ordered e ∧
    t.stream.input.evidence.take 16 = Identity.ordered b ∧
    Sequence.Certificates.Issued 1 e b

/-- Safety and termination in the borrower sequence semantics, for the
graph actually projected from these bytes. -/
def Execution (p : Schema.Program) :=
  ∃ g, graph p = some g ∧ g = Sequence.Demo.series 1 ∧
    Sequence.Covers (g.env Sequence.Demo.rank) ∧ Sequence.Entire (g.env Sequence.Demo.rank)

structure Verified (label : String) (t : Index) (p : Schema.Program) (report : Report)
    (gate : Bool) : Prop where
  source : Exact p
  scalar : Caller.Verified label t p report gate
  replayed : Replayed t
  arithmetic : Sequence.Claims.Obligations 1
  borrower : Execution p
  statements : Recorded t (inventory t gate)

def Bound (label : String) (x : Stream) (report : Report) :=
  ∃ t : Index, t.stream = x ∧
    CoreBytes.encode 64 t.doc = some (Identity.pack x.ofuda) ∧
    ledger t.doc = some t.manifest ∧
    ∃ p gate, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p ∧
      ∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q →
        q = p ∧ Verified label t q report gate

variable {label : String} {x : Stream} {doc tree : J} {report : Report}
  {t : Index} {p : Schema.Program} {gate : Bool}

theorem checked (shape : Recognize.recognize p = some report.shape)
    (scalar : Caller.Verified label t p report gate) (exactSource : Exact p)
    (printed : t.stream.input.statements.take 16 = claims.map Claim.pair)
    (accepted : Replayed t) : Verified label t p report gate := by
  have facts : Sequence.Claims.Obligations 1 := by
    obtain ⟨_,_,_,_,valid⟩ := accepted
    exact Sequence.Certificates.checked valid
  have link := ((Recognize.recognize_iff _ _).mp shape).2.1
  exact ⟨exactSource,scalar,accepted,facts,
    ⟨_,link.1,rfl,Lengths.Use.covers facts,Lengths.Use.viaObligations facts⟩,
    complete scalar printed facts⟩

theorem original (ok : inspect label x doc tree = some report) : Bound label x report := by
  obtain ⟨old,p,cs,e,b,decoded,parsed,expected,files,exactSource,printed,ran⟩ :=
    inspect_iff.mp ok
  have baseline := (Step.inspect_iff.mp (Caller.inspect_iff.mp old).1).1
  obtain ⟨_,_,_,_,loops,_⟩ := Receipt.inspect_iff.mp baseline
  obtain ⟨written,q,readCore,valid⟩ := LoopCheck.tree_iff.mp loops
  cases Option.some.inj (decoded.symm.trans readCore)
  have projected : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p :=
    ⟨256,tree,written,decoded⟩
  obtain ⟨t,same,enc,m,_,g,_,unique⟩ := Caller.original old
  have scalar := (unique p projected).2
  cases same
  cases Option.some.inj (scalar.step.index.linked.decoded.symm.trans parsed)
  have proof := checked (LoopCheck.verify_iff.mp valid).1 scalar exactSource printed
    ⟨e,b,ordered expected,ordered files,ran⟩
  refine ⟨t,rfl,enc,m,p,g,projected,?_⟩
  intro other one
  cases projected.unique one
  exact ⟨rfl,proof⟩

theorem bytes (ok : read label x = some report) : Bound label x report := by
  obtain ⟨_,_,_,_,inspected⟩ := read_iff.mp ok
  exact original inspected

theorem full (ok : read label x = some report) :
    Bound label x report ∧ Receipt.Accepted label x report :=
  ⟨bytes ok,(Caller.caller (refines ok)).2⟩

theorem changed {i : Nat} (lo : i < 16)
    (wrong : x.input.statements[i]? ≠ (claims.map Claim.pair)[i]?) :
    read label x ≠ some report := by
  intro ok
  obtain ⟨_,_,_,_,inspected⟩ := read_iff.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,head,_⟩ := inspect_iff.mp inspected
  exact wrong (by rw [←head,List.getElem?_take_of_lt lo])

#print axioms checked
#print axioms original
#print axioms bytes
#print axioms full
#print axioms changed
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
