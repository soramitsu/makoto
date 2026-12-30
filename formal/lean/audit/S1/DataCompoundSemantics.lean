import DataCompoundResolution

/-! The original Core has unique specification equations and meets
    its contracts at all entries. The choice of a successful resolution
    plan cannot change a single regenerated obligation. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}

theorem allGoals (made : inspect bs level cert fuel = some (p,rows))
    (goals : Quantified.AllGoals p fuel) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Ranked.Correct p := by
  obtain ⟨read,defs,version,scan⟩ := inspection.mp made
  rw [exactRead] at read
  obtain ⟨model,unique⟩ := interpretation defs
  exact ⟨Raw.uniqueAt read,model,unique,
    fun facts => Quantified.correctOfGoals (Calls.sureWithLend true) scan version goals facts⟩

theorem checked (made : inspect bs level cert fuel = some (p,rows))
    (valid : ∀ [m : Meaning], Follows p m → All p rows) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  have goals : Quantified.AllGoals p fuel := Quantified.generated (inspection.mp made).2.2.2 valid
  obtain ⟨read,correct⟩ := allGoals made goals
  exact ⟨read,goals,correct⟩

theorem caller {hint : MapAt} (made : inspect bs level cert fuel = some (p,rows))
    (lemmas : ∀ [m : Meaning], Follows p m → SourceProof.Proved p)
    (ordinary : ∀ [m : Meaning], Follows p m → All p (SourceProof.regular rows))
    (ok : discharged p n hint rows = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ Quantified.AllGoals p fuel ∧ Ranked.Correct p :=
  checked made (fun laws => discharge (lemmas laws) ok (ordinary laws))

theorem unchanged {dep : Nat → Nat} (made : Quantified.inspectAt bs level dep fuel = some (p,rows))
    (defs : accepts p cert = true) : inspect bs level cert fuel = some (p,rows) := by
  obtain ⟨read,_,version,scan⟩ := inspection.mp (layers.trans made)
  exact inspection.mpr ⟨read,defs,version,scan⟩

theorem determined {other : Resolution} {q : Program} {out : Rows}
    (one : inspect bs level cert fuel = some (p,rows))
    (two : inspect bs level other fuel = some (q,out)) : p = q ∧ rows = out := by
  obtain ⟨read,_,_,scan⟩ := inspection.mp one
  obtain ⟨also,_,_,second⟩ := inspection.mp two
  cases Option.some.inj (read.symm.trans also)
  exact ⟨rfl,Option.some.inj (scan.symm.trans second)⟩

#print axioms allGoals
#print axioms checked
#print axioms caller
#print axioms unchanged
#print axioms determined
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
