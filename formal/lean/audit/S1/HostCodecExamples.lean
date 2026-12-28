import HostCodec
import HostArrayExamples

/-! Normalize only calls whose definitions were checked against the
    decoded program. All example questions still use their own polarity. -/
namespace Makoto.S1.HostReserve.VC.Package.Codec
open Schema Raw Full Raw.Full.Goal ExampleGoals ArrayExamples
set_option autoImplicit false
set_option maxHeartbeats 4000000

def rhs : Term → Term
  | .get t (.app 0 (.cons x .nil)) (.int i) =>
    if i = 0 then .bin .mod x (.int 256)
    else if i = 1 then .bin .div x (.int 256)
    else .get t (enc x) (.int i)
  | .app 1 (.cons x (.cons y .nil)) => .bin .add x (.bin .mul (.int 256) y)
  | a => a

variable [m : Meaning] {p : Schema.Program}

theorem value (eqs : Follows p m) (s : Specs p) (ρ : Valuation) (t : Term) :
    (rhs t).val p ρ = t.val p ρ := by
  unfold rhs
  split
  · rename_i ty x i
    split
    · subst i
      simp [Term.valApp,encoded eqs s,numeric,nth]
    split
    · subst i
      simp [Term.valApp,encoded eqs s,numeric,nth]
    · rfl
  · simp [Term.valApp,decoded eqs s,numeric]
  · rfl

def reduce : Term → Term
  | .bin .and x y => .bin .and (reduce x) (reduce y)
  | .not x => .not (reduce x)
  | .bin .eq x y => .bin .eq x (rhs y)
  | t => t

theorem reduceHolds (eqs : Follows p m) (s : Specs p) (ρ : Valuation) (t : Term) :
    (reduce t).holds p ρ ↔ t.holds p ρ := by
  induction t using reduce.induct with
  | case1 x y ih jh => simp only [reduce,Term.holdsAnd,ih,jh]
  | case2 x ih => simp only [reduce,Term.holdsNot,ih]
  | case3 => simp only [reduce,Term.holdsEq,value eqs s]
  | case4 => unfold reduce; split <;> first | rfl | contradiction | grind

def examples (p : Schema.Program) :=
  p.examples.all fun e => (questions p e).any fun qs =>
    qs.all fun t => (evaluate 128 none (reduce t)).any Subtype.val

theorem examplesValid (eqs : Follows p m) (s : Specs p) (ok : examples p = true) :
    Scalar.Verified p := by
  intro e he
  have h := List.all_eq_true.mp ok e he
  unfold questions at h
  cases made : ExampleGoals.plan p e with
  | none => simp [made] at h
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at h
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    intro t mem
    have yes := List.all_eq_true.mp h t mem
    rw [← reduceHolds eqs s]
    cases result : evaluate 128 none (reduce t) with
    | none => simp [result] at yes
    | some v => exact (v.property p ρ (noBinding ρ)).mpr (by simpa [result] using yes)

end Makoto.S1.HostReserve.VC.Package.Codec
