import DataCompoundEquation

/-! Closed positive and negative predicate goals over literal
    arguments. Failure to compute a value establishes neither polarity. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def arguments : Term → Option (List Image)
  | .nil => some []
  | .cons (.int i) xs => do return .int i :: (← arguments xs)
  | .cons (.node .Bool (.bool b) .nil) xs => do return .bool b :: (← arguments xs)
  | _ => none

def answer (p : Program) (n i : Nat) (t : Term) : Option Bool := do
  let f ← p.specFns[i]?
  let xs ← arguments t
  guard (xs.length = f.params.length)
  return truth (← evaluate p n (.given f xs) f.body)

def conclude (p : Program) (n : Nat) : Term → Bool
  | .app i t => answer p n i t == some true
  | .not (.app i t) => answer p n i t == some false
  | _ => false

variable {p : Program} [m : Meaning] {n i : Nat} {t : Term} {b : Bool}

theorem supplied (ρ : Valuation) {xs : List Image} (ok : arguments t = some xs) :
    (t.val p ρ).children = xs := by
  induction t using arguments.induct generalizing xs with
  | case1 => cases ok; rfl
  | case2 _ _ ih | case3 _ _ ih =>
    simp only [arguments,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,tail,rfl⟩ := ok
    rw [← ih tail]
    rfl
  | case4 => simp_all [arguments]

theorem predicate (facts : Follows p m) (ρ : Valuation)
    (ok : answer p n i t = some b) : (Term.app i t).holds p ρ ↔ b = true := by
  simp only [answer,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨f,index,xs,inputs,_,_,d,value,rfl⟩ := ok
  rw [Term.holdsApp,supplied ρ inputs,trueExactly,evaluated facts _ _ _ value]
  exact (facts i f xs index).2

theorem concluded (facts : Follows p m) (ρ : Valuation)
    (ok : conclude p n t = true) : t.holds p ρ := by
  unfold conclude at ok
  split at ok
  · exact (predicate facts ρ (eq_of_beq ok)).mpr rfl
  · rw [Term.holdsNot,predicate facts ρ (eq_of_beq ok)]
    decide
  · contradiction

#print axioms supplied
#print axioms predicate
#print axioms concluded
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
