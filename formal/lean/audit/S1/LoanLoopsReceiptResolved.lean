import LoanLoopsReceiptSyntax

/-! Discharge a demand such as the entry for a reached loop head
against the very same table of proved statements and accepted bytes. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


def Resolved (t : Index) (items : List Claim) (need : Need) : Prop :=
  ∃ i a, AtRow t need i ∧ (∀ j, (names t.manifest)[j]? = some need.id → i = j) ∧
    items[i]? = some a ∧ a.id = need.id ∧ a.proposition ∧
    ∃ key file raw c, t.manifest.rows[i]? = some (a.id,key,file) ∧
      t.stream.input.statements[i]? = some a.pair ∧ t.stream.input.evidence[i]? = some raw ∧
      t.certs[i]? = some c ∧ Identity.hash "goal" (Identity.goal t.manifest a.statement) = some key ∧
      Identity.hash "evidence" raw = some file ∧ EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.id = a.id ∧ Identity.spell c.goal = key ∧
      Identity.spell c.base = t.manifest.base ∧ allowed (selected c) = true

variable {t : Index} {items : List Claim} {p : Schema.Program} {r : Report}

theorem resolved (all : Recorded t items) {need : Need} (hit : Covered t need) :
    Resolved t items need := by
  obtain ⟨i,row,unique⟩ := hit
  have lt : i < t.manifest.rows.length := by
    simpa [names] using (List.getElem?_eq_some_iff.mp row.2.1).choose
  obtain ⟨other,a,otherRow,rest⟩ := all.2 i lt
  cases Option.some.inj (row.1.symm.trans otherRow.1)
  exact ⟨i,a,row,unique,rest⟩

structure Realized (t : Index) (items : List Claim) (p : Schema.Program) (r : Report) : Prop where
  projected : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p
  recorded : Recorded t items
  paths : Execution t p r
  claims : ∀ need, Covered t need → Resolved t items need
  heads : ∀ n : Nat, n ≤ 255 → ∀ (a : Steps.Input) (o : Nat → Choice)
    (h : List Loop.Op) (j : Nat) (b : Code) (k : Stack) (s : Frame) (i : Nat),
    Control.Path (tick (machine p) o) (.enter (counter r.shape.term) [] (argument n a.value) 0)
      (.enter (.loop h j b) k s i) →
      ∃ d ∈ r.entries, d.slot = j ∧ AtLoop p o d h b k s i ∧
        Resolved t items (one d.site "invariant_entry") ∧
        (d.slot = 4 → Resolved t items (one d.site "invariant_preserved") ∧
          Resolved t items (one d.site "termination"))
  results : ∀ n : Nat, n ≤ 255 → ∀ a : Steps.Input, ∃ v s i,
    Resolved t items (one t.plan.done "postcondition") ∧ Infer.Outcome p n a v s ∧
    ∀ o, Control.Path (tick (machine p) o)
      (.enter (counter r.shape.term) [] (argument n a.value) 0)
      (.unwind ⟨.ret v,s,i⟩ [])

theorem realize (core : CoreBytes.Projected (Identity.pack t.stream.input.core) Schema.decode p)
    (all : Recorded t items) (paths : Execution t p r) : Realized t items p r := by
  refine ⟨core,all,paths,fun _ => resolved all,?_,?_⟩
  · intro n fit a o h j b k s i path
    obtain ⟨_,_,_,observed,_⟩ := paths.sites
    obtain ⟨d,mem,slot,_,claims,atHead⟩ := observed n fit a o h j b k s i path
    refine ⟨d,mem,slot,atHead,resolved all claims.1,?_⟩
    intro outer
    exact ⟨resolved all (claims.2 outer).1,resolved all (claims.2 outer).2⟩
  · intro n fit a
    obtain ⟨v,s,i,post,done,every⟩ := paths.returns n fit a
    exact ⟨v,s,i,resolved all post,done,every⟩

#print axioms resolved
#print axioms realize
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
