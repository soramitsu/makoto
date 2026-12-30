import DataArithmeticScale

/-! Collect interval facts in source order. A proven equality
    transfers only a range already established for its right side. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def learn (s : Table) : Term → Table
  | .bin .and (.bin .le (.int lo) a) (.bin .le b (.int hi)) =>
    if a == b then record s a ⟨lo,hi⟩ else s
  | .bin .eq a b =>
    match inferBand s b with
    | some span => record s a span
    | none => s
  | _ => s

def prove (s : Table) : Term → Bool
  | .bin .and a b => prove s a && prove s b
  | .bin .le a b =>
    match inferBand s a,inferBand s b with
    | some l,some r => decide (l.hi ≤ r.lo)
    | _,_ => false
  | _ => false

def accept (g : Obligation) := prove (g.hyps.foldl learn []) g.claim

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Table}
    {t : Term} {g : Obligation}

theorem learned (known : Sound p ρ s) (yes : t.holds p ρ) : Sound p ρ (learn s t) := by
  unfold learn
  split
  · split
    · rename_i eq
      cases beq_iff_eq.mp eq
      exact recorded known yes
    exact known
  · split
    · rename_i found
      apply recorded known
      rw [Term.holdsEq.mp yes]
      exact inferred known found
    exact known
  exact known

theorem accumulated {ts : List Term} (known : Sound p ρ s)
    (facts : Receipts.Agreement.TrueAt p ρ ts) : Sound p ρ (ts.foldl learn s) := by
  induction ts generalizing s with
  | nil => exact known
  | cons a ts ih =>
    exact ih (learned known (facts a (by simp))) fun t m => facts _ (List.mem_cons_of_mem _ m)

theorem proved (known : Sound p ρ s) (ok : prove s t = true) : t.holds p ρ := by
  fun_induction prove s t
  · rename_i left right
    exact ⟨left (Bool.and_eq_true_iff.mp ok).1,right (Bool.and_eq_true_iff.mp ok).2⟩
  · rename_i b a
    have left := (inferred known a).2
    have right := (inferred known b).1
    rw [Term.holdsLe]
    exact Int.le_trans left (Int.le_trans (of_decide_eq_true ok) right)
  all_goals contradiction

theorem valid (ok : accept g = true) : g.Valid p := by
  intro ρ _ facts
  have start : Sound p ρ [] := fun _ _ hit => by contradiction
  exact proved (accumulated start facts) ok

open Carriers.Live

def method (fuel rounds : Nat) : Method where
  solve p c := (Splicing.combined fuel rounds).solve p c || accept (Receipts.dutyOf c)
  sound facts ok := by
    rcases Bool.or_eq_true_iff.mp ok with old | new
    · exact (Splicing.combined fuel rounds).sound facts old
    exact Receipts.asDuty.mp (valid new)

#print axioms learned
#print axioms accumulated
#print axioms proved
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
