import LoanLoopsReceiptPaths

/-! One stream, one canonical Core and one nonempty ordered table.
Receipt identity and execution proof have separate foundations. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open CoreVC.Native.Verify (parse packBytes)

def Accepted (label : String) (x : Stream) (r : Report) : Prop :=
  ∃ (t : Index) (p : Schema.Program),
    t.stream = x ∧
    CoreBytes.encode 64 t.doc = some (Identity.pack x.ofuda) ∧
    ledger t.doc = some t.manifest ∧
    (∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q ↔ q = p) ∧
    0 < t.manifest.rows.length ∧ t.plan.rows.length = t.manifest.rows.length ∧
    (∀ i, i < t.manifest.rows.length → ∃ need, AtRow t need i) ∧
    (∀ q, CoreBytes.Projected (Identity.pack x.input.core) Schema.decode q →
      Indexed label t q r ∧ LoopCheck.Sound q r ∧ Execution t q r)

variable {label : String} {x : Stream} {doc tree : J} {r : Report}

theorem checked (ok : inspect label x doc tree = some r) : Accepted label x r := by
  obtain ⟨m,p,plan,auth,body,decode,code,tied⟩ := inspect_iff.mp ok
  obtain ⟨cs,linked⟩ := anchored auth
  have complete : Indexed label ⟨doc,x,m,cs,plan⟩ p r := ⟨linked,code,tied⟩
  obtain ⟨enc,ledger,_⟩ := authenticate_iff.mp auth
  obtain ⟨exactCore,p',read,valid⟩ := LoopCheck.tree_iff.mp body
  cases Option.some.inj (read.symm.trans decode)
  have core : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p :=
    ⟨256,tree,exactCore,decode⟩
  have correct := LoopCheck.sound valid
  have paths := history complete correct
  obtain ⟨size,rows,_⟩ := total complete
  obtain ⟨i,atIndex,_⟩ := paths.step.1
  have positive : 0 < m.rows.length := by
    have index := (List.getElem?_eq_some_iff.mp atIndex.2.1).choose
    have lt : i < m.rows.length := by simpa [names] using index
    omega
  refine ⟨_,p,rfl,enc,ledger,fun q => ⟨fun h => h.unique core,fun h => h.symm ▸ core⟩,
    positive,size,rows,?_⟩
  intro q alternative
  cases core.unique alternative
  exact ⟨complete,correct,paths⟩

theorem bytes (ok : read label x = some r) : Accepted label x r := by
  obtain ⟨_,_,_,_,signed⟩ := read_iff.mp ok
  exact checked signed

theorem refines (ok : read label x = some r) :
    Recognize.Issuance.read label x = some r.shape ∧
    LoopCheck.readBytes x.input.core = some r := by
  obtain ⟨doc,tree,header,data,passed⟩ := read_iff.mp ok
  obtain ⟨m,_,_,issued,verified,_⟩ := inspect_iff.mp passed
  obtain ⟨encoded,p,core,valid⟩ := LoopCheck.tree_iff.mp verified
  refine ⟨Recognize.Issuance.read_iff.mpr ⟨doc,tree,header,data,?_⟩,?_⟩
  · exact Recognize.Issuance.inspect_iff.mpr ⟨⟨m,issued⟩,
      Recognize.tree_iff.mpr ⟨encoded,p,core,(verify_iff.mp valid).1⟩⟩
  · rw [samePack] at verified
    exact Option.bind_eq_some_iff.mpr ⟨tree,data,verified⟩

theorem changed_label (bad : Identity.hash "ofuda" x.ofuda ≠ some label) :
    read label x = none := by
  cases got : read label x with
  | none => rfl
  | some r =>
    have wrong := wrongLabel bad
    rw [(refines got).1] at wrong
    contradiction

theorem repeated_input (bad :
    ¬(x.input.statements.map Prod.fst).Nodup ∨ ¬x.input.evidence.Nodup) :
    read label x = none := by
  cases got : read label x with
  | none => rfl
  | some r =>
    have wrong := repeated (label := label) bad
    rw [(refines got).1] at wrong
    contradiction

theorem changed_classes {m : Identity.Manifest} {p : Schema.Program} {plan : Plan}
    (head : ledger doc = some m) (known : Schema.decode tree = some p)
    (code : compile p r.shape = some plan)
    (bad : classes doc ≠ some (plan.rows.map Need.reason)) :
    inspect label x doc tree ≠ some r := by
  intro ok
  obtain ⟨other,q,table,yes,_,decoded,parsed,claims⟩ := inspect_iff.mp ok
  cases Option.some.inj (head.symm.trans (authenticate_iff.mp yes).2.1)
  cases Option.some.inj (known.symm.trans decoded)
  cases Option.some.inj (code.symm.trans parsed)
  exact bad claims.2.1

#print axioms checked
#print axioms bytes
#print axioms refines
#print axioms changed_classes
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
