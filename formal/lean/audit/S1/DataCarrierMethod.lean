import DataCarrierRelax
import DataEquationEvidence
import HostTypedCarrierScope

/-! Any sound original rule can be tried on a claim under fewer
    type assumptions. Restore the full carriers before using its result. -/
namespace Makoto.S1.Raw.Full.Goal.Carriers.Live
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi

structure Method where
  solve : Schema.Program → Claim → Bool
  sound : ∀ {p : Schema.Program} [m : Meaning] {c : Claim},
    Follows p m → solve p c = true → @Claim.valid m p c

def equations (n : Nat) : Method where
  solve p := Erased.Interleaved.Table.Compound.Recursive.settled p n
  sound facts := Erased.Interleaved.Table.Compound.Recursive.justified facts

def weaken : Claim → Claim
  | .obligation g => .obligation (relax g)
  | .example a => .example a

def TrueFor (m : Meaning) (p : Schema.Program) : Claim → Prop
  | .obligation g => Carriers.Valid m p g
  | .example a => ∀ ρ, @Term.holds m p a ρ

def Available (p : Schema.Program) (c : Claim) :=
  Supplied p (variables c) ∧ ∀ t ∈ Scope.terms c, ∀ ty ∈ Scope.quantified t, ∃ d, Fit p false ty d

def domains (p : Schema.Program) (n : Nat) (c : Claim) :=
  accepted p n (variables c) && Scope.valid p n c

variable {p : Schema.Program} {m : Meaning} {c : Claim} {s : Method} {n : Nat}

theorem lifted (ok : @Claim.valid m p (weaken c)) : TrueFor m p c := by
  cases c with
  | obligation g => exact liftProof ok
  | «example» _ => exact ok

theorem entails (ok : TrueFor m p c) : @Claim.valid m p c := by
  cases c with
  | obligation g => exact originalProof ok
  | «example» _ => exact ok

theorem available (ok : domains p n c = true) : Available p c := by
  obtain ⟨xs,ts⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨supplies xs,fun _ mem _ => Scope.available ts mem⟩

theorem solved (facts : Follows p m) (ok : s.solve p (weaken c) = true) : TrueFor m p c :=
  lifted (s.sound facts ok)

theorem cannotProveFalse (facts : Follows p m) (ok : domains p n c = true) (s : Method) :
    s.solve p (weaken (.obligation (refutation (variables c)))) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact rejectFalse (available ok).1 m (solved facts yes)

#print axioms lifted
#print axioms entails
#print axioms available
#print axioms solved
#print axioms cannotProveFalse
end Makoto.S1.Raw.Full.Goal.Carriers.Live
