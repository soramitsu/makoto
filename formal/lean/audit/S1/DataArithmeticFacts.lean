import DataArithmeticOrder

/-! Length and remainder bounds are independent of control flow.
    Positive equality and nonzero-length hypotheses give further facts. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def consequences : Term → List Term
  | .bin .eq a b => [.bin .eq (.len a) (.len b)]
  | .not (.bin .eq (.len a) (.int 0))
  | .bin .ne (.len a) (.int 0) => [.bin .lt (.int 0) (.len a)]
  | _ => []

def intrinsic : Term → List Term
  | .len a => [.bin .le (.int 0) (.len a)]
  | .bin .mod a (.int k) =>
    if 0 < k then [.bin .le (.int 0) (.bin .mod a (.int k)),
                   .bin .lt (.bin .mod a (.int k)) (.int k)] else []
  | _ => []

def gather : Term → List Term
  | .bin op a b => intrinsic (.bin op a b) ++ gather a ++ gather b
  | .not a => gather a
  | t => intrinsic t

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {t : Term}

theorem consequent (yes : t.holds p ρ) : Receipts.Agreement.TrueAt p ρ (consequences t) := by
  unfold consequences
  split
  · simp only [Term.holdsEq] at yes
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp only [Term.holdsEq,Term.valLen,yes]
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp [Image.int] at yes ⊢
    exact Nat.pos_of_ne_zero (by simpa using yes)
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp [Image.int] at yes ⊢
    exact Nat.pos_of_ne_zero (by simpa using yes)
  exact fun _ h => by cases h

theorem inherent (t : Term) : Receipts.Agreement.TrueAt p ρ (intrinsic t) := by
  unfold intrinsic
  split
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    simp
  · rename_i a k
    split
    · rename_i pos
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simpa only [Term.holdsLe,Term.valBin,Term.valInt,Image.numInt,numeric] using
          Int.emod_nonneg (a.val p ρ).num (Int.ne_of_gt pos)
      obtain rfl := List.mem_singleton.mp hu
      simpa only [Term.holdsLt,Term.valBin,Term.valInt,Image.numInt,numeric] using
        Int.emod_lt_of_pos (a.val p ρ).num pos
    exact fun _ h => by cases h
  exact fun _ h => by cases h

theorem observed (t : Term) : Receipts.Agreement.TrueAt p ρ (gather t) := by
  fun_induction gather t
  case case1 left right =>
    intro u hu
    rcases List.mem_append.mp hu with other | b
    · rcases List.mem_append.mp other with a | a
      · exact inherent _ u a
      exact left u a
    exact right u b
  case case2 down => exact down
  exact inherent _

#print axioms consequent
#print axioms inherent
#print axioms observed
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
