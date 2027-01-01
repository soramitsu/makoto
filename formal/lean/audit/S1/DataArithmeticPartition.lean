import DataArithmeticIntervals

/-! A special value, a failed bound, and the remaining interval cover
    every data value. Discharge the original conclusion for all three cases. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def consequences (given : Term) : Term → List Term
  | .bin .imp a b => if given == a then [b] else []
  | .bin .iff a b => if given == b then [a] else if given == a then [b] else []
  | _ => []

def suppose (g : Obligation) (x : Term) : Obligation :=
  {g with hyps := g.hyps.flatMap (consequences x) ++ Receipts.Intervals.pieces x ++ g.hyps}

def option (n : Nat) (g : Obligation) (x : Term) :=
  let h := suppose g x
  review n h || review n (Receipts.Focus.simplify h)

def partition (n : Nat) (g : Obligation) : Term → Bool
  | .bin .imp (.bin .and (.bin .ne x k) (.bin .or (.bin .le y a) (.bin .gt z b))) _ =>
    x == y && x == z && option n g (.bin .eq x k) &&
      option n g (.bin .and (.bin .ne x k) (.bin .or (.bin .le x a) (.bin .gt x b))) &&
      option n g (.bin .and (.bin .lt a x) (.bin .le x b))
  | _ => false

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation}
    {x t : Term} {hs : List Term} {n : Nat}

theorem consequence (yes : x.holds p ρ) (fact : t.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (consequences x t) := by
  intro h mem
  unfold consequences at mem
  split at mem
  · split at mem <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    obtain rfl := List.mem_singleton.mp mem
    exact fact yes
  · rw [Term.holdsIff] at fact
    split at mem
    · rename_i eq
      cases beq_iff_eq.mp eq
      obtain rfl := List.mem_singleton.mp mem
      exact fact.mpr yes
    split at mem <;> try contradiction
    rename_i eq
    cases beq_iff_eq.mp eq
    obtain rfl := List.mem_singleton.mp mem
    exact fact.mp yes
  contradiction

theorem supposed (facts : Receipts.Agreement.TrueAt p ρ g.hyps) (yes : x.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (suppose g x).hyps := by
  intro h mem
  rcases List.mem_append.mp mem with earlier | old
  · rcases List.mem_append.mp earlier with extra | piece
    · obtain ⟨a,known,hit⟩ := List.mem_flatMap.mp extra
      exact consequence yes (facts _ known) h hit
    exact Receipts.Intervals.implied yes _ piece
  exact facts _ old

theorem chosen (pass : option n g x = true) : (suppose g x).Valid p :=
  (Bool.or_eq_true_iff.mp pass).elim reviewed (fun ok => Receipts.Focus.simplified (reviewed ok))

theorem partitioned (pass : partition n g t = true) : g.Valid p := by
  unfold partition at pass
  split at pass <;> try contradiction
  rename_i x k y a z b result
  simp only [Bool.and_eq_true,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨rfl,rfl⟩,special⟩,outside⟩,inside⟩ := pass
  intro ρ typed facts
  by_cases eq : x.val p ρ = k.val p ρ
  · exact chosen special ρ typed (supposed (g := g) facts eq)
  by_cases good : (a.val p ρ).num < (x.val p ρ).num ∧ (x.val p ρ).num ≤ (b.val p ρ).num
  · exact chosen inside ρ typed (supposed (g := g) facts good)
  have bad : (x.val p ρ).num ≤ (a.val p ρ).num ∨ (x.val p ρ).num > (b.val p ρ).num := by omega
  exact chosen outside ρ typed (supposed (g := g) facts ⟨eq,bad⟩)

#print axioms consequence
#print axioms supposed
#print axioms chosen
#print axioms partitioned
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Bands
