import DataErasedCompoundOfuda
import DataErasedCompoundStatements
import HostFlowDynamicOfudaPosition

/-! Verify the public rows and supplied receipt bytes in ledger order.
    Entry keys and goal identities come from decoded Core and regenerated
    scalar statements. The two groups of files supply the arithmetic proof.
    The additional call laws never consume an Ofuda row. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
open Schema NativeProof EvidenceReplay CoreVC.Native
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

abbrev Aligned (p : Schema.Program) (q : Questions) (h : Ledger) : Prop :=
  p.package = h.header.package ∧
  q.all.map (fun g => (g.id,g.kind,SHA256.tagged "goal" (goalBytes h g.render))) =
    h.header.entries.map (fun e => (e.id,e.cls,some e.goal))

private def group : List (List Bridge.Goal) → List Receipts.File → List (List Receipts.File)
  | [],_ => []
  | gs::rest,fs => fs.take gs.length :: group rest (fs.drop gs.length)

def distribute (x : Input) (q : Questions) (h : Ledger) : SourceProof.Proofs :=
  let fs := h.header.entries.zipWith (fun e bytes => Receipts.File.mk e.goal bytes) x.files
  ⟨h.header.base,group q.lemmas fs,group q.functions (fs.drop q.lemmas.flatten.length)⟩

abbrev Selected (x : Input) (h : Ledger) (proof : SourceProof.Proofs) : Prop :=
  proof.base = h.header.base ∧
  (proof.lemmas.flatten ++ proof.functions.flatten).map Receipts.File.bytes = x.files ∧
  (proof.lemmas.flatten ++ proof.functions.flatten).map Receipts.File.goal =
    h.header.entries.map (·.goal)

def verify (x : Input) (level dep : Nat → Nat) (fuel n : Nat) : Option (Schema.Program × Rows) := do
  let h ← authenticate x
  let (p,rows) ← Quantified.inspectAt x.core level dep fuel
  let q ← questions p rows
  guard (Aligned p q h)
  let proof := distribute x q h
  guard (Selected x h proof)
  verifyInferredFiles x.core level dep fuel n proof

structure Linked (x : Input) (p : Schema.Program) (rows : Rows) (h : Ledger) (q : Questions) : Prop where
  document : ∀ other, Represents x.ofuda other ↔ other = h
  header : ∀ other, Ofuda.Represents x.ofuda other ↔ other = h.header
  profile : h.header.profile = "makoto-linear/4"
  identities : Bound x h
  simple : printable p
  issued : questions p rows = some q
  aligned : Aligned p q h
  selected : Selected x h (distribute x q h)
  checked : FileOrder p rows (distribute x q h)

variable {x : Input} {level dep : Nat → Nat} {fuel n : Nat} {p : Schema.Program} {rows : Rows}
    {h : Ledger} {q : Questions}

private theorem source {proof : SourceProof.Proofs}
    (ok : verifyInferredFiles x.core level dep fuel n proof = some (p,rows)) :
    Quantified.inspectAt x.core level dep fuel = some (p,rows) := by
  simp only [verifyInferredFiles,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,_,_,_,_,_,rfl,rfl⟩ := ok
  exact made

theorem verified (ok : verify x level dep fuel n = some (p,rows)) :
    (∀ other, Raw.Represents x.core other ↔ other = p) ∧
    (∃ h q, Linked x p rows h q) ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨h,auth,⟨_,_⟩,made,q,issued,_,aligned,_,selected,run⟩ := ok
  obtain ⟨read,digests⟩ := authenticated.mp auth
  obtain ⟨doc,head,profile⟩ := unique read
  obtain ⟨raw,checked,all,goals,correct⟩ := verifiedInferredFiles run
  cases Option.some.inj (made.symm.trans (source (x := x) run))
  exact ⟨raw,⟨h,q,doc,head,profile,digests,supported issued,issued,aligned,selected,checked⟩,
    all,goals,correct⟩

theorem Linked.atPosition (proof : Linked x p rows h q) {i : Nat} {g : Bridge.Goal}
    (point : q.all[i]? = some g) :
    ∃ entry file, h.header.entries[i]? = some entry ∧ x.files[i]? = some file ∧
      g.id = entry.id ∧ g.kind = entry.cls ∧
      SHA256.tagged "goal" (goalBytes h g.render) = some entry.goal ∧
      SHA256.tagged "evidence" file = some entry.evidence ∧
      ∃ c, EvidenceRead.read file = some c ∧ EvidenceWire.canonical c = some file ∧
        c.toExpected = ⟨"makoto-linear/4",h.header.base,g.id,entry.goal⟩ := by
  have same := congrArg (fun xs => xs[i]?) proof.aligned.2
  simp only [List.getElem?_map,point,Option.map_some] at same
  cases pos : h.header.entries[i]? with
  | none => simp [pos] at same
  | some entry =>
    simp only [pos,Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
    obtain ⟨_,_,_,_,_,_,files,certs⟩ := proof.identities
    have found := congrArg (fun xs => xs[i]?) files
    simp only [List.getElem?_map,pos,Option.map_some] at found
    obtain ⟨file,atFile,digest⟩ := Option.map_eq_some_iff.mp found
    have indexed : Ofuda.headers h.header x.files = true := by
      obtain ⟨cs,read,eq⟩ := Option.map_eq_some_iff.mp certs
      simp only [Ofuda.headers,read,Option.any_some,eq,decide_true]
    obtain ⟨raw,c,atRaw,read,wire,identity⟩ := Ofuda.certAt indexed pos
    cases Option.some.inj (atFile.symm.trans atRaw)
    refine ⟨entry,file,rfl,atFile,same.1,same.2.1,same.2.2,digest,c,read,wire,?_⟩
    simpa only [Ofuda.Header.ask,proof.profile,same.1] using identity

#print axioms verified
#print axioms Linked.atPosition
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
