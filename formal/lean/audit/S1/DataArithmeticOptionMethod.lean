import DataArithmeticOptionIndices

/-! Prove comparisons and conjunctions of option results without a
    declaration-order, source-name or package-name assumption. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def compare (p : Schema.Program) (fuel depth : Nat) (g : Obligation)
    (x y : Term) (equal : Bool) :=
  (read p fuel depth g y).any fun ans =>
    let t : Target := ⟨ans.val,equal⟩
    (read p fuel depth g x).any (fun r => t.accepts r.val) || fulfills p fuel depth g x t

def check (p : Schema.Program) (fuel depth : Nat) (g : Obligation) : Term → Bool
  | .bin .and a b => check p fuel depth g a && check p fuel depth g b
  | .bin .eq a b => compare p fuel depth g a b true
  | .bin .ne a b => compare p fuel depth g a b false
  | _ => false

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation}
    {a b : Term} {g : Obligation} {depth fuel : Nat}

theorem compared (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (given : Receipts.Agreement.TrueAt p ρ g.hyps) {equal : Bool}
    (ok : compare p fuel depth g a b equal = true) :
    (a.val p ρ = b.val p ρ ↔ equal = true) := by
  simp only [compare,Option.any_eq_true,Bool.or_eq_true] at ok
  obtain ⟨ans,_,pass⟩ := ok
  rw [ans.property ρ facts fits given]
  rcases pass with ⟨r,_,good⟩ | finite
  · rw [r.property ρ facts fits given]
    exact accepted good
  exact fulfilled facts fits given finite

theorem checked (facts : Follows p m) (fits : Receipts.Fields.Appropriate p ρ g.binders)
    (given : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : check p fuel depth g a = true) : a.holds p ρ := by
  fun_induction check p fuel depth g a
  · rename_i left right
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact Term.holdsAnd.mpr ⟨left x,right y⟩
  · exact Term.holdsEq.mpr ((compared facts fits given ok).mpr rfl)
  · rw [Term.holdsNe,ne_eq,compared facts fits given ok]
    simp
  contradiction

def extra (p : Schema.Program) (fuel rounds : Nat) (g : Obligation) :=
  check p (fuel * 12) (fuel + rounds) g g.claim

theorem valid (facts : Follows p m) (ok : extra p fuel depth g = true) :
    g.Valid p := fun _ fits given => checked facts fits given ok

def method (fuel rounds : Nat) : Method where
  solve p c := (Regions.method fuel rounds).solve p c || extra p fuel rounds (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (Regions.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid facts fresh)

omit m in
theorem frontier {t : Packet} :
    work (method fuel depth) p t =
      (work (Regions.method fuel depth) p t).filter
        (fun q => !extra p fuel depth (Receipts.dutyOf (weaken q.1))) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

omit m in
theorem reduces {i : Nat} {t : Packet} {c : Claim}
    (left : (c,i) ∈ work (method fuel depth) p t) : (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact Regions.reduces (List.mem_filter.mp left).1

#print axioms compared
#print axioms checked
#print axioms valid
#print axioms frontier
#print axioms reduces
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Optional
