import HostMixedReceiptWeighted

/-! Rewrite only later premises using earlier positive equalities.
    A replacement is confined to value positions. Keep the original
    declarations and the left to right order of the retained facts. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay

open Agreement

def small : Term → Bool
  | .bin .eq (.var _) t => decide (units t ≤ 32)
  | _ => false

def keep : Term → Bool
  | .prop true => false
  | .bin .eq a b => decide (a ≠ b)
  | _ => true

def rewriteNext (hs : List Term) (t : Term) : Term :=
  formula (hs.filter small) t

def accumulate (hs : List Term) (t : Term) : List Term :=
  let f := rewriteNext hs t
  if keep f then hs ++ [f] else hs

def simplify (g : Obligation) : Obligation :=
  let hs := g.hyps.foldl accumulate []
  {g with hyps := hs,claim := rewriteNext hs g.claim}

def prepare (g : Obligation) : Obligation :=
  focus (simplify (Intervals.split (focus g)))

variable [Meaning] {p : Schema.Program} {ρ : Valuation}
    {xs hs : List Term} {g : Obligation}

theorem rewritten (facts : TrueAt p ρ hs) (t : Term) :
    (rewriteNext hs t).holds p ρ ↔ t.holds p ρ :=
  sameTruth (fun h m => facts h (List.mem_filter.mp m).1) t

theorem prefixFacts (acc : TrueAt p ρ hs) (original : TrueAt p ρ xs) :
    TrueAt p ρ (xs.foldl accumulate hs) := by
  induction xs generalizing hs with
  | nil => exact acc
  | cons a xs ih =>
    rw [List.foldl_cons]
    refine ih ?_ (fun h m => original h (List.mem_cons_of_mem _ m))
    simp only [accumulate]
    split
    · intro t mem
      rcases List.mem_append.mp mem with m | m
      · exact acc t m
      cases List.mem_singleton.mp m
      exact (rewritten acc _).mpr (original a (by simp))
    exact acc

theorem simplified (valid : (simplify g).Valid p) : g.Valid p := by
  intro ρ typed hs
  have acc : TrueAt p ρ [] := by simp [TrueAt]
  have ready := prefixFacts acc (xs := g.hyps) hs
  exact (rewritten ready _).mp (valid ρ typed ready)

theorem prepared (valid : (prepare g).Valid p) : g.Valid p :=
  restore (Intervals.combined (simplified (restore valid)))

end Receipts.Focus

#print axioms Receipts.Focus.rewritten
#print axioms Receipts.Focus.prefixFacts
#print axioms Receipts.Focus.simplified
#print axioms Receipts.Focus.prepared
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
