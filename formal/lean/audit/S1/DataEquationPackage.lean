import DataEquationRules

/-! The symbolic extension keeps every previously accepted package
    and the same obligations, including each law at a direct lemma call. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}
variable {bound : Nat}

def symbolic (bs : List UInt8) (level : Nat → Nat) (cert : Resolution) (fuel n bound : Nat) :
    Option (Program × Rows) := do
  let (p,rows) ← inspect bs level cert fuel
  guard (lemmas p bound)
  guard ((SourceProof.regular rows).all fun item => item.2.all (byEquation p bound))
  guard (discharged p n (infer p rows) rows)
  return (p,rows)

theorem preserved (ok : prove bs level cert fuel n bound = some (p,rows)) :
    symbolic bs level cert fuel n bound = some (p,rows) := by
  simp only [prove,symbolic,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,List.all_eq_true] at ok ⊢
  obtain ⟨⟨p,rows⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩ := ok
  refine ⟨(p,rows),made,(),decl,(),?_,(),calls,rfl,rfl⟩
  intro item mem g hit
  simp only [byEquation,ordinary item mem g hit,Bool.true_or]

theorem certified (ok : symbolic bs level cert fuel n bound = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ [m : Meaning], Follows p m → SourceProof.Proved p ∧ All p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [symbolic,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩ := ok
  have regular : ∀ [m : Meaning], Follows p m → All p (SourceProof.regular rows) :=
    fun laws _ mem _ hit => validEquation laws (List.all_eq_true.mp (List.all_eq_true.mp ordinary _ mem) _ hit)
  obtain ⟨read,goals,correct⟩ := caller made (fun laws => established laws decl) regular calls
  exact ⟨read,fun laws => ⟨established laws decl,
    discharge (established laws decl) calls (regular laws)⟩,goals,correct⟩

#print axioms preserved
#print axioms certified
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
