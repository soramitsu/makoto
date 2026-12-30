import DataErasedCompoundInfer

/-! Infer the call substitutions from regenerated rows. Bind every declaration
    and ordinary function receipt by position, including repeated keys, and
    replay each against that exact obligation. The base and goal digest values
    are parameters supplied by the caller, as in the underlying receipt audit. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema NativeProof Receipts
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5300000

def verifyInferredFiles (bs : List UInt8) (level dep : Nat → Nat) (fuel n : Nat)
    (proof : SourceProof.Proofs) : Option (Program × Rows) := do
  let (p,rows) ← Quantified.inspectAt bs level dep fuel
  guard (SourceProof.declarations p proof.base proof.lemmas)
  guard (Receipts.complete proof.base p proof.functions (SourceProof.regular rows))
  guard (discharged p n (infer p rows) rows)
  return (p,rows)

variable {bs base : Cert.Bytes} {level dep : Nat → Nat} {fuel n : Nat}
    {proof : SourceProof.Proofs} {p : Program} {rows : Rows}

theorem inferredFiles_iff :
    verifyInferredFiles bs level dep fuel n proof = some (p,rows) ↔
      verifyFiles bs level dep fuel n proof (infer p rows) = some (p,rows) := by
  simp only [verifyInferredFiles,verifyFiles,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor <;> rintro ⟨⟨p,rows⟩,made,a,decl,b,regular,c,calls,rfl,rfl⟩ <;>
    exact ⟨⟨p,rows⟩,made,a,decl,b,regular,c,calls,rfl,rfl⟩

def BoundRow (base : Cert.Bytes) (name : List Key → Obligation → String)
    (fs : List File) (gs : List Obligation) : Prop :=
  fs.length = gs.length ∧ ∀ (j : Nat) x g, fs[j]? = some x → gs[j]? = some g →
    ∃ c, EvidenceRead.read x.bytes = some c ∧
      c.toExpected = ⟨"makoto-linear/4",base,name ((gs.take j).map key).reverse g,x.goal⟩ ∧
      Package.files.check x.bytes g = true

structure FileOrder (p : Program) (rows : Rows) (proof : SourceProof.Proofs) : Prop where
  lemmaCount : proof.lemmas.length = p.lemmas.length
  lemmas : ∀ i l, p.lemmas[i]? = some l →
    ∃ fs gs, proof.lemmas[i]? = some fs ∧ LemmaQuestions.goals p i = some gs ∧
      BoundRow proof.base (SourceProof.lemmaName l) fs gs
  functionCount : proof.functions.length = rows.length
  functions : ∀ (a i : Nat) (gs : List Obligation), rows[a]? = some (i,gs) →
    ∃ f fs, p.fns[i]? = some f ∧ proof.functions[a]? = some fs ∧
      BoundRow proof.base (identifier f) fs (gs.filter (·.cls != .lemmaLaw))

private theorem atFile {fs : List File} {gs : List Obligation}
    (ok : Package.row Package.files (fs.map File.bytes) gs = true)
    {j : Nat} {x : File} {g : Obligation} (xi : fs[j]? = some x) (gi : gs[j]? = some g) :
    Package.files.check x.bytes g = true := by
  induction fs generalizing gs j with
  | nil => simp at xi
  | cons a tail ih =>
    cases gs with
    | nil => simp at gi
    | cons b more =>
      simp only [List.map_cons,Package.row,Bool.and_eq_true] at ok
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at xi gi
        cases xi; cases gi
        exact ok.1
      | succ j => exact ih ok.2 xi gi

theorem ordered (decl : SourceProof.declarations p proof.base proof.lemmas = true)
    (regular : Receipts.complete proof.base p proof.functions (SourceProof.regular rows) = true) :
    FileOrder p rows proof := by
  simp only [SourceProof.declarations,Bool.and_eq_true,decide_eq_true_eq] at decl
  obtain ⟨len,all⟩ := addressed regular
  have same : proof.functions.length = rows.length := by
    simpa only [SourceProof.regular,List.length_map] using len
  refine ⟨decl.1,?_,same,?_⟩
  · intro i l ix
    have hit := List.all_eq_true.mp decl.2 (l,i) (List.mem_zipIdx_iff_getElem?.mpr ix)
    simp only [Option.any_eq_true,Bool.and_eq_true] at hit
    obtain ⟨fs,fi,gs,gi,registered,replayed⟩ := hit
    obtain ⟨count,pair⟩ := SourceProof.registered registered
    refine ⟨fs,gs,fi,gi,count,fun j x g xi done => ?_⟩
    obtain ⟨c,read,bind⟩ := pair j x g xi done
    exact ⟨c,read,by simpa using bind,atFile replayed xi done⟩
  · intro a i gs ix
    have less : a < proof.functions.length := by
      rw [same]
      exact List.getElem?_eq_some_iff.mp ix |>.choose
    have file := List.getElem?_eq_getElem less
    obtain ⟨f,inside,checked⟩ := all a i _ (gs.filter (·.cls != .lemmaLaw)) file
      (by simp [SourceProof.regular,ix])
    obtain ⟨count,pair⟩ := Receipts.paired checked
    refine ⟨f,_,inside,file,count,fun j x g xi done => ?_⟩
    obtain ⟨c,read,bind,valid⟩ := pair j x g xi done
    exact ⟨c,read,by simpa using bind,valid⟩

theorem verifiedInferredFiles
    (ok : verifyInferredFiles bs level dep fuel n proof = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ FileOrder p rows proof ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  obtain ⟨read,goals,correct⟩ := verifiedFiles (inferredFiles_iff.mp ok)
  simp only [verifyInferredFiles,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,_,_,decl,_,regular,_,calls,rfl,rfl⟩ := ok
  refine ⟨read,ordered decl regular,fun m => ?_,goals,correct⟩
  letI := m
  have lemmas := SourceProof.declared decl
  exact ⟨lemmas,discharge lemmas calls (Evidence.valid (Receipts.covered regular))⟩

#print axioms inferredFiles_iff
#print axioms ordered
#print axioms verifiedInferredFiles
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
