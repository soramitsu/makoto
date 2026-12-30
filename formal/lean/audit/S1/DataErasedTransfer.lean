import DataErasedDerive

/-! Recover the law at a call by composing the checked precondition
    and declaration sequents. Check each supplied integer
    expression. Verify every specialized sequent and require the
    declaration conclusion to agree with the exact call law. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

open SourceProof Receipts

/-- Function, source site and chosen declaration determine the map
    from declaration variables to caller slots or integer expressions. -/
abbrev Hint := Nat → Option Nat → Nat → Arguments

def useAt (p : Program) (hint : Hint) (i : Nat) (gs : List Obligation) (g : Obligation) :=
  p.lemmas.zipIdx.any fun (_,j) =>
    (LemmaQuestions.goals p j).any fun ds =>
      ds.all (bindable (hint i g.site j)) &&
      enables g (gs.filter (·.cls != .lemmaLaw)) (ds.map (onRow (hint i g.site j)))

def discharged (p : Program) (hint : Hint) (rows : Rows) :=
  rows.all fun item => item.2.all fun g =>
    g.cls != .lemmaLaw || useAt p hint item.1 item.2 g

def verify (bs : Cert.Bytes) (level definitions : Nat → Nat) (fuel : Nat)
    (proof : Proofs) (hint : Hint) : Option (Program × Rows) := do
  let (p,rows) ← assemble (Calls.sureWith true) bs (fun _ => true) level fuel
  guard (wide p = wide (table p))
  guard (Laws.modeled p definitions)
  guard (declarations p proof.base proof.lemmas)
  guard (complete proof.base p proof.functions (regular rows))
  guard (discharged p hint rows)
  return (p,rows)

variable {p : Program} {rows : Rows} {hint : Hint} {i : Nat} {g : Obligation}
    {gs : List Obligation} {bs : Cert.Bytes} {proof : Proofs}
    {level definitions : Nat → Nat} {fuel : Nat}

theorem transferred [Meaning] (lemmas : SourceProof.Proved p) (ok : useAt p hint i gs g = true)
    (ordinary : ∀ x ∈ gs.filter (·.cls != .lemmaLaw), x.Valid p) : g.Valid p := by
  simp only [useAt,List.any_eq_true,Option.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨l,j⟩,mem,ds,made,checks,join⟩ := ok
  obtain ⟨_,other,valid⟩ := lemmas j l (List.mem_zipIdx_iff_getElem?.mp mem)
  rw [made] at other
  cases Option.some.inj other
  apply enabled join ordinary
  intro x done
  obtain ⟨y,seen,rfl⟩ := List.mem_map.mp done
  exact renamed (List.all_eq_true.mp checks y seen) (valid y seen)

theorem discharge [Meaning] (lemmas : SourceProof.Proved p)
    (ok : discharged p hint rows = true) (valid : All p (regular rows)) : All p rows := by
  intro item mem g here
  have checked := valid _ (List.mem_map_of_mem (f := fun x => (x.1,x.2.filter (·.cls != .lemmaLaw))) mem)
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok item mem) g here
  rcases Bool.or_eq_true_iff.mp h with ordinary | call
  · exact checked g (List.mem_filter.mpr ⟨here,ordinary⟩)
  · exact transferred lemmas call checked

theorem verified (ok : verify bs level definitions fuel proof hint = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, @SourceProof.Proved m p ∧ @All m p rows ∧ @Package.Correct m p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,same,_,ground,_,lemmas,_,regular,_,calls,rfl,rfl⟩ := ok
  have total : ∀ m, @All m p rows := by
    intro m
    letI := m
    exact discharge (declared lemmas) calls (Evidence.valid (covered regular))
  have existsM := Laws.existsMeaning ground
  obtain ⟨m,eqs⟩ := existsM
  have correct : ∀ n,
      (∀ q, Raw.Represents bs q ↔ q = p) ∧ @Package.Correct n p := by
    intro n
    letI := n
    exact correctBytes (Calls.sureWithLend true) made same (total n)
  refine ⟨(correct m).1,⟨m,eqs⟩,fun n => ?_⟩
  letI := n
  exact ⟨declared lemmas,total n,(correct n).2⟩

#print axioms transferred
#print axioms discharge
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Transfer
