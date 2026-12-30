import DataArithmeticMethod

/-! Use the other arm of a certified disjunction when the first
    arm implies an impossible Boolean equality. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def related : Term → Bool
  | .bin .eq (.var _) (.var _) | .bin .eq (.var _) (.test ..)
  | .bin .eq (.var _) (.node .Bool _ _) => true
  | .bin .imp _ (.bin .eq (.var _) (.var _))
  | .bin .imp _ (.bin .eq (.var _) (.test ..))
  | .bin .imp _ (.bin .eq (.var _) (.node .Bool _ _)) => true
  | _ => false

def candidate : Term → Bool
  | .bin .eq _ (.node .Bool (.bool _) .nil) => true
  | _ => false

def implied (hs : List Term) (a : Term) := a :: hs.flatMap (Receipts.Agreement.fire [a])

def reduceSplit (hs : List Term) : Term → List Term
  | .bin .or a b =>
    if candidate a && candidate b then
      if Receipts.Agreement.supports (a :: hs) (.prop false) then implied hs b
      else if Receipts.Agreement.supports (b :: hs) (.prop false) then implied hs a
      else []
    else []
  | _ => []

def step (hs : List Term) :=
  let picked := hs.flatMap (reduceSplit (hs.filter related))
  picked ++ hs

def enrich (g : Obligation) : Obligation :=
  let hs := step (step g.hyps)
  {g with hyps := hs ++ Receipts.Agreement.facts (hs.filter related)}

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {t a : Term}
    {hs : List Term} {g : Obligation}

theorem impliedTrue (facts : Receipts.Agreement.TrueAt p ρ hs) (yes : a.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (implied hs a) := by
  intro h mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact yes
  obtain ⟨t,known,hit⟩ := List.mem_flatMap.mp tail
  have onlyA : Receipts.Agreement.TrueAt p ρ [a] := by
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact yes
  exact Receipts.Agreement.fired onlyA (facts t known) h hit

theorem impossible (facts : Receipts.Agreement.TrueAt p ρ hs)
    (ok : Receipts.Agreement.supports (a :: hs) (.prop false) = true) : ¬a.holds p ρ := by
  intro yes
  have full : Receipts.Agreement.TrueAt p ρ (a :: hs) := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact yes
    exact facts _ later
  exact Bool.false_ne_true (Receipts.Agreement.supported full ok)

theorem eliminated (facts : Receipts.Agreement.TrueAt p ρ hs) (yes : t.holds p ρ) :
    Receipts.Agreement.TrueAt p ρ (reduceSplit hs t) := by
  unfold reduceSplit
  split
  · rw [Term.holdsOr] at yes
    split
    · split
      · rename_i no
        exact impliedTrue facts (yes.resolve_left (impossible facts no))
      split
      · rename_i no
        exact impliedTrue facts (yes.resolve_right (impossible facts no))
      exact fun _ m => by cases m
    exact fun _ m => by cases m
  exact fun _ m => by cases m

theorem stepTrue (facts : Receipts.Agreement.TrueAt p ρ hs) :
    Receipts.Agreement.TrueAt p ρ (step hs) := by
  intro h mem
  rcases List.mem_append.mp mem with picked | old
  · obtain ⟨t,known,found⟩ := List.mem_flatMap.mp picked
    exact eliminated (fun x m => facts x (List.mem_filter.mp m).1) (facts t known) h found
  exact facts h old

theorem enriched (facts : Receipts.Agreement.TrueAt p ρ g.hyps) :
    Receipts.Agreement.TrueAt p ρ (enrich g).hyps := by
  have twice := stepTrue (stepTrue facts)
  intro h mem
  rcases List.mem_append.mp mem with first | later
  · exact twice h first
  exact Receipts.Agreement.derived (fun x m => twice x (List.mem_filter.mp m).1) h later

#print axioms impliedTrue
#print axioms impossible
#print axioms eliminated
#print axioms stepTrue
#print axioms enriched
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic.Splicing
