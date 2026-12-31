import HostTypedGroupSource
import DataErasedMeaning

/-! Check applications in public statements, including all hypotheses
    and under binders. Once every slot is declared, validity under a
    single solution of the original equations suffices. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Generated.Groups

variable {p : Schema.Program} {t : Packet} {bs : List UInt8} {u : Ranked.LexRank.Groups.Scheme}
    {ids : List Nat} {drivers : Drivers} {M N : Meaning} {d : Nat} {c : Claim}
    {xs : List Var}

def declared (p : Schema.Program) (j : Nat) := decide (j < p.specFns.length)

def confined (p : Schema.Program) : Claim → Bool
  | .obligation g => Goal.Erased.dependsOn (declared p) g
  | .example a => Goal.Erased.mentions (declared p) a

def Proven (p : Schema.Program) (t : Packet) (M : Meaning) :=
  ∀ c ∈ published t, @Claim.valid M p c

theorem agreement (order : Ranked.LexRank.Groups.check p u = true)
    (a : Goal.Follows p M) (b : Goal.Follows p N) :
    Goal.Same M N (declared p) := by
  intro i hit
  have eq := (Ranked.LexRank.Groups.interpreted order).2 M N a b i
  have bound := of_decide_eq_true hit
  exact ⟨funext fun xs => (eq xs bound).1,funext fun xs => (eq xs bound).2⟩

theorem transfer (eq : Goal.Same M N (declared p)) (inside : confined p c = true)
    (proof : @Claim.valid M p c) : @Claim.valid N p c := by
  cases c with
  | obligation g => exact Goal.Erased.transport eq inside proof
  | «example» a =>
    intro ρ
    unfold Term.holds
    rw [← Goal.Erased.sameTerm eq inside]
    exact proof ρ

theorem anySolution (order : Ranked.LexRank.Groups.check p u = true)
    (refs : (published t).all (confined p) = true) (law : Goal.Follows p M) :
    AllGoals p t ↔ Proven p t M := by
  refine ⟨fun goals => goals M law,?_⟩
  intro proof N eq c member
  exact transfer (agreement order law eq) (List.all_eq_true.mp refs c member) (proof c member)

theorem single (order : Ranked.LexRank.Groups.check p u = true)
    (refs : (published t).all (confined p) = true) :
    AllGoals p t ↔ Proven p t (Ranked.LexRank.Groups.model p u) :=
  anySolution order refs (Ranked.LexRank.Groups.interpreted order).1

#print axioms agreement
#print axioms transfer
#print axioms anySolution
#print axioms single
end Generated.Groups
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
