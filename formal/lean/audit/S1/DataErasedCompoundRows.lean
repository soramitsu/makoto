import DataErasedCompoundCheck
import DataErasedQuantifiedPackage

/-! Discharge a call law by specializing a checked declaration. The hint
    only selects candidate terms. Each actual needs its carrier, the
    premises must follow in order, and the final claim must match. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

abbrev MapAt := Nat → Option Nat → Nat → Arguments

def useAt (p : Program) (n : Nat) (hint : MapAt) (i : Nat) (gs : List Obligation) (g : Obligation) :=
  p.lemmas.zipIdx.any fun (_,j) =>
    (LemmaQuestions.goals p j).any fun ds =>
      let r := hint i g.site j
      ds.all (bindable p n g r) &&
        Transfer.enables g (gs.filter (·.cls != .lemmaLaw)) (ds.map (onRow g r))

def discharged (p : Program) (n : Nat) (hint : MapAt) (rows : Rows) :=
  rows.all fun item => item.2.all fun g =>
    g.cls != .lemmaLaw || useAt p n hint item.1 item.2 g

variable {p : Program} {n i : Nat} {hint : MapAt} {gs : List Obligation}
    {g : Obligation} {rows : Rows}

theorem transferred [Meaning] (lemmas : SourceProof.Proved p) (ok : useAt p n hint i gs g = true)
    (ordinary : ∀ x ∈ gs.filter (·.cls != .lemmaLaw), x.Valid p) : g.Valid p := by
  simp only [useAt,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨l,j⟩,mem,ds,made,checks,join⟩ := ok
  obtain ⟨_,other,valid⟩ := lemmas j l (List.mem_zipIdx_iff_getElem?.mp mem)
  rw [made] at other
  cases Option.some.inj other
  apply Transfer.enabled join ordinary
  intro x done
  obtain ⟨y,seen,rfl⟩ := List.mem_map.mp done
  exact specialize (List.all_eq_true.mp checks y seen) (valid y seen)

theorem discharge [Meaning] (lemmas : SourceProof.Proved p)
    (ok : discharged p n hint rows = true) (valid : All p (SourceProof.regular rows)) :
    All p rows := by
  intro item mem g here
  have regular := valid _ (List.mem_map_of_mem (f := fun x => (x.1,x.2.filter (·.cls != .lemmaLaw))) mem)
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok item mem) g here
  rcases Bool.or_eq_true_iff.mp h with ordinary | call
  · exact regular g (List.mem_filter.mpr ⟨here,ordinary⟩)
  · exact transferred lemmas call regular

variable {bs : List UInt8} {level dep : Nat → Nat} {fuel : Nat}

/-- The original decoded program and every regenerated goal, including
    the extra call laws, under every interpretation of the definitions. -/
theorem packageChecked (made : Quantified.inspectAt bs level dep fuel = some (p,rows))
    (lemmas : ∀ [m : Meaning], Follows p m → SourceProof.Proved p)
    (ordinary : ∀ [m : Meaning], Follows p m → All p (SourceProof.regular rows))
    (ok : discharged p n hint rows = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Quantified.AllGoals p fuel ∧ Ranked.Correct p :=
  Quantified.checked made (fun laws => discharge (lemmas laws) ok (ordinary laws))

def verifyFiles (bs : List UInt8) (level dep : Nat → Nat) (fuel n : Nat)
    (proof : SourceProof.Proofs) (hint : MapAt) : Option (Program × Rows) := do
  let (p,rows) ← Quantified.inspectAt bs level dep fuel
  guard (SourceProof.declarations p proof.base proof.lemmas)
  guard (Receipts.complete proof.base p proof.functions (SourceProof.regular rows))
  guard (discharged p n hint rows)
  return (p,rows)

theorem verifiedFiles {proof : SourceProof.Proofs}
    (ok : verifyFiles bs level dep fuel n proof hint = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [verifyFiles,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,decl,_,regular,_,laws,rfl,rfl⟩ := ok
  exact packageChecked made (fun _ => SourceProof.declared decl)
    (fun _ => Evidence.valid (Receipts.covered regular)) laws

#print axioms transferred
#print axioms discharge
#print axioms packageChecked
#print axioms verifiedFiles
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound
