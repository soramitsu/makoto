import LoanCallerSound

/-! A successful reader checks all arithmetic after the borrower prefix.
The unique Core projection has the specified return and writeback
under every schedule of the existing private-counter machine. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


def Bound (label : String) (x : Stream) (report : Report) :=
  ∃ t : Index, t.stream = x ∧
    CoreBytes.encode 64 t.doc = some (Identity.pack x.ofuda) ∧
    ledger t.doc = some t.manifest ∧
    ∃ p gate, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p ∧
      ∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q →
        q = p ∧ Verified label t q report gate

variable {label : String} {x : Stream} {doc tree : J} {report : Report}

theorem original (ok : inspect label x doc tree = some report) : Bound label x report := by
  obtain ⟨helper,m,p,plan,b,l,e,f,g,accept⟩ := inspect_iff.mp ok
  obtain ⟨older,m',p',plan',a,d,h,charged⟩ := Step.inspect_iff.mp helper
  cases Option.some.inj (l.symm.trans a)
  cases Option.some.inj (e.symm.trans d)
  cases Option.some.inj (f.symm.trans h)
  obtain ⟨other,q,candidate,auth,loops,qread,built,fitted⟩ := Receipt.inspect_iff.mp older
  obtain ⟨enc,ledgerRead,_⟩ := authenticate_iff.mp auth
  cases Option.some.inj (l.symm.trans ledgerRead)
  cases Option.some.inj (e.symm.trans qread)
  cases Option.some.inj (f.symm.trans built)
  obtain ⟨cs,linked⟩ := anchored auth
  have indexed : Indexed label ⟨doc,x,m,cs,plan⟩ p report := ⟨linked,f,fitted⟩
  obtain ⟨written,u,decoded,valid⟩ := LoopCheck.tree_iff.mp loops
  cases Option.some.inj (e.symm.trans decoded)
  have projected : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p :=
    ⟨256,tree,written,e⟩
  have connection := ((Recognize.recognize_iff _ _).mp (LoopCheck.verify_iff.mp valid).1).2.1
  refine ⟨⟨doc,x,m,cs,plan⟩,rfl,enc,l,p,b,projected,?_⟩
  intro q same
  cases projected.unique same
  exact ⟨rfl,checked (LoopCheck.verify_iff.mp valid).1 (Step.checked indexed connection charged) g accept⟩

theorem bytes (ok : read label x = some report) : Bound label x report := by
  obtain ⟨_,_,_,_,inspected⟩ := read_iff.mp ok
  exact original inspected

theorem caller (ok : read label x = some report) :
    Bound label x report ∧ Receipt.Accepted label x report :=
  ⟨bytes ok,Receipt.bytes (Step.refines (refines ok))⟩

theorem badWeights {r : Rule} {plan : Plan} {i : Nat} {file : Bytes} {c : Cert}
    (raw : x.input.evidence[i]? = some file) (parsed : EvidenceRead.read file = some c)
    (bad : ShortWire.verify 8192 (sent r) c.weights ≠ some ()) :
    ¬ Charge r x plan i := fun h => bad (decode raw parsed h.2.2).2.2.2.2

theorem alteredText {r : Rule} {plan : Plan} {i : Nat}
    (bad : x.input.statements[i]? ≠ some ((site plan r).id,(generated r).statement)) :
    ¬ Charge r x plan i := fun h => bad h.2.1

#print axioms original
#print axioms bytes
#print axioms caller
#print axioms badWeights
#print axioms alteredText
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
