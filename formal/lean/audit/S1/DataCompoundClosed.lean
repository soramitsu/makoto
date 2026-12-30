import DataCompoundPredicate
import DataCompoundFiles

/-! Use a checked predicate computation in a declaration or ordinary
    row. Call laws still require an instantiation of a checked lemma. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}
variable {bound : Nat}

def solved (p : Program) (bound : Nat) (g : Obligation) :=
  admits g || conclude p bound g.claim

def lemmas (p : Program) (bound : Nat) :=
  p.lemmas.zipIdx.all fun (_,j) => (LemmaQuestions.goals p j).any (·.all (solved p bound))

def prove (bs : List UInt8) (level : Nat → Nat) (cert : Resolution) (fuel n bound : Nat) :
    Option (Program × Rows) := do
  let (p,rows) ← inspect bs level cert fuel
  guard (lemmas p bound)
  guard ((SourceProof.regular rows).all fun item => item.2.all (solved p bound))
  guard (discharged p n (infer p rows) rows)
  return (p,rows)

theorem sound [m : Meaning] {g : Obligation} (facts : Follows p m)
    (ok : solved p bound g = true) : g.Valid p := by
  rcases Bool.or_eq_true_iff.mp ok with regular | computed
  · exact valid regular
  exact fun ρ _ _ => concluded facts ρ computed

theorem established [m : Meaning] (facts : Follows p m)
    (ok : lemmas p bound = true) : SourceProof.Proved p := by
  intro i l index
  have hit := List.all_eq_true.mp ok (l,i) (List.mem_zipIdx_iff_getElem?.mpr index)
  simp only [Option.any_eq_true] at hit
  obtain ⟨gs,made,done⟩ := hit
  exact ⟨gs,made,fun _ mem => sound facts (List.all_eq_true.mp done _ mem)⟩

theorem proved (ok : prove bs level cert fuel n bound = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ [m : Meaning], Follows p m → SourceProof.Proved p ∧ All p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [prove,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩ := ok
  have regular : ∀ [m : Meaning], Follows p m → All p (SourceProof.regular rows) :=
    fun laws _ mem _ hit => sound laws (List.all_eq_true.mp (List.all_eq_true.mp ordinary _ mem) _ hit)
  obtain ⟨read,goals,correct⟩ := caller made (fun laws => established laws decl) regular calls
  exact ⟨read,fun laws => ⟨established laws decl,
    discharge (established laws decl) calls (regular laws)⟩,goals,correct⟩

#print axioms sound
#print axioms established
#print axioms proved
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
