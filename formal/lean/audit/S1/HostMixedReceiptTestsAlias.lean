import HostMixedReceiptService
import HostMixedReceiptAliases

/-! Normalize length expressions after each substitution, including
    equations under a reflected test. Each step preserves the meaning
    of the current formula for every valuation satisfying prior facts.
    Compare native_proof/context.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Contextual

open HostReserve.VC.Package


open Agreement
def rewriteTest (hs : List Term) : Term → Term
  | .test b t => .test b (formula hs t)
  | t => t
def tested (hs : List Term) : Term → Term
  | .bin .and a b => .bin .and (tested hs a) (tested hs b)
  | .bin .or a b => .bin .or (tested hs a) (tested hs b)
  | .bin .imp a b => .bin .imp (tested hs a) (tested hs b)
  | .bin .iff a b => .bin .iff (tested hs a) (tested hs b)
  | .not a => .not (tested hs a)
  | .bin op a b => .bin op (rewriteTest hs a) (rewriteTest hs b)
  | t => t
def change (hs : List Term) (t : Term) : Term :=
  let s := hs.filter Focus.small
  Sequences.simplify (tested s (formula s t))
def appendFact (hs : List Term) (t : Term) : List Term :=
  let f := change hs t
  if Focus.keep f then hs ++ [f] else hs
def norm (g : Obligation) : Obligation :=
  let s := (Intervals.split g).hyps.foldl appendFact []
  {g with hyps := s,claim := change s g.claim}


variable [Meaning] {p : Schema.Program} {ρ : Valuation} {hs : List Term}

theorem testValue (facts : TrueAt p ρ hs) (t : Term) :
    (rewriteTest hs t).val p ρ = t.val p ρ := by
  cases t <;> try rfl
  simp only [rewriteTest,Term.valTest,sameTruth facts]

theorem tests (facts : TrueAt p ρ hs) (t : Term) :
    (tested hs t).holds p ρ ↔ t.holds p ρ := by
  induction t <;> try rfl
  case not a ih => simp [tested,ih]
  case bin op a b ih jh =>
    cases op <;> simp [tested,testValue facts,ih,jh] <;> rfl

theorem equivalent (facts : TrueAt p ρ hs) (t : Term) :
    (change hs t).holds p ρ ↔ t.holds p ρ := by
  have small : TrueAt p ρ (hs.filter Focus.small) :=
    fun h m => facts h (List.mem_filter.mp m).1
  simp only [change,Sequences.exactClaim,tests small,sameTruth small]

theorem factsAfter {xs : List Term} (acc : TrueAt p ρ hs) (original : TrueAt p ρ xs) :
    TrueAt p ρ (xs.foldl appendFact hs) := by
  induction xs generalizing hs with
  | nil => exact acc
  | cons a xs ih =>
    rw [List.foldl_cons]
    refine ih ?_ (fun h m => original h (List.mem_cons_of_mem _ m))
    simp only [appendFact]
    split
    · intro t mem
      rcases List.mem_append.mp mem with m | m
      · exact acc t m
      cases List.mem_singleton.mp m
      exact (equivalent acc _).mpr (original a (by simp))
    exact acc

theorem normalized {g : Obligation} (valid : (norm g).Valid p) : g.Valid p := by
  apply Intervals.combined
  intro ρ typed hs
  have acc : TrueAt p ρ [] := by simp [TrueAt]
  have ready := factsAfter acc (xs := (Intervals.split g).hyps) hs
  exact (equivalent ready _).mp (valid ρ typed ready)

end Receipts.Contextual

#print axioms Receipts.Contextual.testValue
#print axioms Receipts.Contextual.tests
#print axioms Receipts.Contextual.equivalent
#print axioms Receipts.Contextual.factsAfter
#print axioms Receipts.Contextual.normalized
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
