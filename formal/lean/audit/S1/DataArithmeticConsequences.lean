import DataArithmeticBalance

/-! Resolve either side of an equivalence from the other,
    including a proved negation. Reuse additive cancellation for data equalities. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def result (es : Edges) (n : Nat) (target a b : Term) :=
  (target == a && boolean es n true b) || (target == .not a && boolean es n false b)

def useIff (es : Edges) (n : Nat) (target : Term) : Term → Bool
  | .bin .iff a b => result es n target a b || result es n target b a
  | _ => false

def cancel : Term → Bool
  | .bin .eq a b => balanced a b
  | _ => false

def derived (n : Nat) (g : Obligation) :=
  cancel g.claim || g.hyps.any (useIff (Ranges.network (additional g)) n g.claim)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {g : Obligation} {n : Nat}
    {es : Edges} {a b t u : Term}

theorem resulting (known : Ordered p ρ es) (link : a.holds p ρ ↔ b.holds p ρ)
    (ok : result es n t a b = true) : t.holds p ρ := by
  simp only [result,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with ⟨rfl,yes⟩ | ⟨rfl,no⟩
  · exact link.mpr ((polar known yes).mpr rfl)
  exact fun left => Bool.false_ne_true ((polar known no).mp (link.mp left))

theorem applied (known : Ordered p ρ es) (yes : u.holds p ρ)
    (ok : useIff es n t u = true) : t.holds p ρ := by
  unfold useIff at ok
  split at ok <;> try contradiction
  rw [Term.holdsIff] at yes
  exact (Bool.or_eq_true_iff.mp ok).elim (resulting known yes) (resulting known yes.symm)

theorem cancelled (ok : cancel t = true) : t.holds p ρ := by
  unfold cancel at ok
  split at ok <;> try contradiction
  exact equal ok

theorem deduced (ok : derived n g = true) : g.Valid p := by
  intro ρ _ facts
  rcases Bool.or_eq_true_iff.mp ok with hit | used
  · exact cancelled hit
  obtain ⟨h,mem,found⟩ := List.any_eq_true.mp used
  exact applied (Ranges.justified (introduced (g := g) facts)) (facts h mem) found

#print axioms resulting
#print axioms applied
#print axioms cancelled
#print axioms deduced
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
