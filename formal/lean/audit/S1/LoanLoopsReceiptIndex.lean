import LoanLoopsReceiptSites

/-! Every inferred obligation has one index containing the corresponding
Ofuda class and ID, original statement and decoded certificate. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

structure Index where
  doc : J
  stream : Stream
  manifest : Identity.Manifest
  certs : List Cert
  plan : Plan

def AtRow (t : Index) (need : Need) (i : Nat) : Prop :=
  t.plan.rows[i]? = some need ∧ (names t.manifest)[i]? = some need.id ∧
  (∃ kinds, classes t.doc = some kinds ∧ kinds[i]? = some need.reason) ∧
  Position t.stream t.manifest t.certs i

def Covered (t : Index) (need : Need) : Prop :=
  ∃ i, AtRow t need i ∧ ∀ j, (names t.manifest)[j]? = some need.id → i = j

structure Indexed (label : String) (t : Index) (p : Schema.Program) (r : Report) : Prop where
  linked : Recognize.Issuance.Linked label t.stream t.manifest t.certs
  plan : compile p r.shape = some t.plan
  aligned : Aligned t.doc t.manifest r t.plan

variable {label : String} {t : Index} {p : Schema.Program} {r : Report}
  {need : Need} {i : Nat}

theorem ordered (issued : Indexed label t p r) (atIndex : t.plan.rows[i]? = some need) :
    AtRow t need i := by
  obtain ⟨ids,reasons,_⟩ := issued.aligned
  have row : (names t.manifest)[i]? = some need.id := by
    rw [ids,List.getElem?_map,atIndex]
    rfl
  have size : i < t.manifest.rows.length := by
    have bound := (List.getElem?_eq_some_iff.mp row).choose
    simpa [names] using bound
  exact ⟨atIndex,row,⟨_,reasons,by rw [List.getElem?_map,atIndex]; rfl⟩,
    issued.linked.rows i size⟩

theorem listed (issued : Indexed label t p r) (mem : need ∈ t.plan.rows) : Covered t need := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
  have row := ordered issued atIndex
  have once : (names t.manifest).Nodup := issued.linked.declarations ▸ issued.linked.once.1
  exact ⟨i,row,fun _ match_ =>
    (List.getElem?_inj (List.getElem?_eq_some_iff.mp row.2.1).choose once).mp
      (row.2.1.trans match_.symm)⟩

theorem total (issued : Indexed label t p r) :
    t.plan.rows.length = t.manifest.rows.length ∧
    (∀ i, i < t.manifest.rows.length → ∃ need, AtRow t need i) ∧
    (∀ need ∈ t.plan.rows, Covered t need) := by
  have size : t.plan.rows.length = t.manifest.rows.length := by
    simpa only [names,List.length_map] using congrArg List.length issued.aligned.1.symm
  refine ⟨size,?_,fun _ mem => listed issued mem⟩
  intro i lt
  have bound : i < t.plan.rows.length := size.symm ▸ lt
  exact ⟨_,ordered issued (List.getElem?_eq_getElem bound)⟩

theorem named (row : AtRow t need i) :
    ∃ statement key file raw c,
      t.manifest.rows[i]? = some (need.id,key,file) ∧
      t.stream.input.statements[i]? = some (need.id,statement) ∧
      t.stream.input.evidence[i]? = some raw ∧ t.certs[i]? = some c ∧
      Identity.hash "goal" (Identity.goal t.manifest statement) = some key ∧
      Identity.hash "evidence" raw = some file ∧ EvidenceRead.read raw = some c ∧
      EvidenceWire.canonical c = some raw ∧ c.id = need.id ∧
      Identity.spell c.goal = key ∧ Identity.spell c.base = t.manifest.base ∧
      allowed (selected c) = true := by
  obtain ⟨_,index,_,id,statement,key,file,raw,c,entry,fields⟩ := row
  simp only [names,List.getElem?_map,entry,Option.map_some,Option.some.injEq] at index
  subst id
  exact ⟨statement,key,file,raw,c,entry,fields⟩

theorem extra (issued : Indexed label t p r) (mem : need ∈ t.plan.extra) : Covered t need :=
  listed issued (of_decide_eq_true (List.all_eq_true.mp issued.aligned.2.2 _
    (List.mem_append_right _ mem)))

theorem associated (issued : Indexed label t p r) (d : Entry) (exists_ : d ∈ r.entries)
    (mem : need ∈ checkpoint d) : Covered t need :=
  listed issued (of_decide_eq_true (List.all_eq_true.mp issued.aligned.2.2 _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,exists_,mem⟩))))

#print axioms ordered
#print axioms total
#print axioms named
#print axioms associated
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
