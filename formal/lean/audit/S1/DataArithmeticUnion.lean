import DataArithmeticIntervals

/-! Combine a closed interval and an isolated value using the least
    enclosing interval. Lift reversed comparisons over conjunctions. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def learnCase (s : Table) : Term → Table
  | .bin .or (.bin .and (.bin .le (.int lo) a) (.bin .le b (.int hi))) (.bin .eq c (.int k)) =>
    if a == b && a == c then record s a ⟨min lo k,max hi k⟩ else s
  | t => learn s t

def ordered : Term → Term
  | .bin .and a b => .bin .and (ordered a) (ordered b)
  | .bin .ge a b => .bin .le b a
  | t => t

def covers (g : Obligation) := prove (g.hyps.foldl learnCase []) (ordered g.claim)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : Table}
    {t : Term} {g : Obligation}

theorem learnedCase (known : Sound p ρ s) (yes : t.holds p ρ) :
    Sound p ρ (learnCase s t) := by
  unfold learnCase
  split
  · split
    · rename_i ok
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      apply recorded known
      simp only [Term.holdsOr,Term.holdsAnd,Term.holdsLe,Term.holdsEq,Term.valInt,Image.numInt] at yes
      simp only [encloses]
      rcases yes with bounds | eq
      · omega
      rw [eq,Image.numInt]
      omega
    exact known
  exact learned known yes

theorem folded {ts : List Term} (known : Sound p ρ s) (facts : Receipts.Agreement.TrueAt p ρ ts) :
    Sound p ρ (ts.foldl learnCase s) := by
  induction ts generalizing s with
  | nil => exact known
  | cons a ts ih =>
    exact ih (learnedCase known (facts a (by simp))) fun t m => facts _ (List.mem_cons_of_mem _ m)

theorem converted (t : Term) : (ordered t).holds p ρ ↔ t.holds p ρ := by
  fun_induction ordered t <;> simp_all

theorem covered (ok : covers g = true) : g.Valid p := by
  intro ρ _ facts
  have start : Sound p ρ [] := fun _ _ hit => by contradiction
  exact (converted _).mp (proved (folded start facts) ok)

#print axioms learnedCase
#print axioms folded
#print axioms converted
#print axioms covered
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
