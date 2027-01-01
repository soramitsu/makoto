import DataArithmeticRegionReads

/-! Check universal and pointwise reads against the original hypotheses.
    The previous solver handles all arithmetic side conditions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Regions
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Carriers.Live

def follows (s : Method) (p : Schema.Program) (g : Obligation) (w : Window) : Bool :=
  empty s p g w || g.hyps.any fun h => (read h).any fun u =>
    aligned u w && (exit s p g u w || written s p g u w)

def check (s : Method) (p : Schema.Program) (g : Obligation) : Term → Bool
  | .bin .and a b => check s p g a && check s p g b
  | .bin .eq (.get ty a i) v =>
    g.hyps.any fun h => (read h).any fun w => point s p g w ty a i v
  | t => (read t).any (follows s p g)

variable {p : Schema.Program} [m : Meaning] {ρ : Valuation} {g : Obligation}
    {a : Term} {w : Window} {s : Method}

theorem followsFrom (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : follows s p g w = true) : MeaningAt p ρ w := by
  simp only [follows,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,Option.any_eq_true] at ok
  rcases ok with zero | ⟨h,mem,u,hit,same,method⟩
  · exact vacuous facts typed hs zero
  have prior := (opened hit).mp (hs _ mem)
  rcases method with done | next
  · exact survives facts typed hs prior same done
  exact changed facts typed hs prior same next

theorem checked (facts : Follows p m) (typed : Receipts.Fields.Appropriate p ρ g.binders)
    (hs : Receipts.Agreement.TrueAt p ρ g.hyps)
    (ok : check s p g a = true) : a.holds p ρ := by
  fun_induction check s p g a
  · rename_i left right
    rw [Bool.and_eq_true] at ok
    exact Term.holdsAnd.mpr ⟨left ok.1,right ok.2⟩
  · simp only [List.any_eq_true,Option.any_eq_true] at ok
    obtain ⟨h,mem,u,hit,found⟩ := ok
    exact atPoint facts typed hs ((opened hit).mp (hs _ mem)) found
  · obtain ⟨u,hit,found⟩ := (Option.any_eq_true ..).mp ok
    exact (opened hit).mpr (followsFrom facts typed hs found)

def extra (s : Method) (p : Schema.Program) (g : Obligation) := check s p g g.claim

theorem valid (facts : Follows p m) (ok : extra s p g = true) : g.Valid p :=
  fun _ typed hs => checked facts typed hs ok

def method (fuel rounds : Nat) : Method where
  solve p c := (ClosedTerms.method fuel rounds).solve p c ||
    extra (ClosedTerms.method fuel rounds) p (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | fresh
    · exact (ClosedTerms.method fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid facts fresh)

omit m in
theorem frontier {fuel n : Nat} {t : Packet} :
    work (method fuel n) p t =
      (work (ClosedTerms.method fuel n) p t).filter
        (fun q => !extra (ClosedTerms.method fuel n) p (Receipts.dutyOf (weaken q.1))) := by
  simp only [work,method,List.filter_filter,Bool.not_or,Bool.and_comm]

omit m in
theorem reduces {fuel n i : Nat} {t : Packet} {c : Claim}
    (left : (c,i) ∈ work (method fuel n) p t) : (c,i) ∈ work (equations fuel) p t := by
  rw [frontier] at left
  exact ClosedTerms.reduces (List.mem_filter.mp left).1

#print axioms followsFrom
#print axioms checked
#print axioms valid
#print axioms frontier
#print axioms reduces
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Regions
