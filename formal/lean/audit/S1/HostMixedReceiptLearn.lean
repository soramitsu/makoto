import HostMixedReceiptEquality

/-! Establish a normalized set of facts from positive hypotheses.
    Boolean tests are reflected only when the original equality
    determines their value. Avoid recursively expanding large aliases. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

def units : Term → Nat
  | .bin _ a b | .cons a b | .get _ a b => 1 + units a + units b
  | .app _ a | .node _ _ a | .len a | .neg a | .field _ _ a | .not a => 1 + units a
  | _ => 1

def decision : Term → List Term
  | .bin .eq (.test _ a) t =>
    if t = Term.yes then Intervals.pieces a else if t = Term.no then [.not a] else []
  | _ => []

def learn (s : List Term) (h : Term) : List Term :=
  let f := formula s h
  if units f ≤ 192 then f :: (decision f ++ s) else s

def fire (s : List Term) : Term → List Term
  | .bin .imp a b => if a ∈ s then Intervals.pieces b else []
  | _ => []

def facts (hs : List Term) : List Term :=
  let s := hs.foldl learn []
  s ++ s.flatMap (fire s)

variable [Meaning] {p : Schema.Program} {ρ : Valuation}

def TrueAt (p : Schema.Program) (ρ : Valuation) (hs : List Term) :=
  ∀ h ∈ hs, h.holds p ρ

theorem decided {h : Term} (yes : h.holds p ρ) : TrueAt p ρ (decision h) := by
  unfold decision
  split
  · rename_i a k t
    simp only [Term.holdsEq,Term.valTest] at yes
    split
    · rename_i top
      subst t
      exact Intervals.implied (judgedYes.mp yes)
    split
    · rename_i low
      subst t
      intro b here
      obtain rfl := List.mem_singleton.mp here
      rw [Term.holdsNot]
      intro truth
      have positive := judgedYes.mpr truth
      unfold Image.yes at positive
      rw [positive] at yes
      change Image.bool true = Image.bool false at yes
      cases yes
    exact fun _ mem => by contradiction
  exact fun _ mem => by contradiction

theorem learned {s : List Term} {h : Term}
    (old : TrueAt p ρ s) (yes : h.holds p ρ) : TrueAt p ρ (learn s h) := by
  have proof := (sameTruth old h).mpr yes
  simp only [learn]
  split
  · intro t mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact proof
    rcases List.mem_append.mp rest with left | right
    · exact decided proof t left
    exact old t right
  exact old

theorem available {s hs : List Term} (old : TrueAt p ρ s)
    (yes : TrueAt p ρ hs) : TrueAt p ρ (hs.foldl learn s) := by
  induction hs generalizing s with
  | nil => exact old
  | cons a rest ih =>
    exact ih (learned old (yes a (by simp))) fun h m => yes h (List.mem_cons_of_mem _ m)

theorem fired {s : List Term} {h : Term}
    (old : TrueAt p ρ s) (yes : h.holds p ρ) : TrueAt p ρ (fire s h) := by
  unfold fire
  split
  · split
    · rename_i inside
      exact Intervals.implied (yes (old _ inside))
    exact fun _ mem => by contradiction
  exact fun _ mem => by contradiction

theorem derived {hs : List Term} (old : TrueAt p ρ hs) : TrueAt p ρ (facts hs) := by
  have base := available (s := []) (fun _ m => by contradiction) old
  intro h m
  rcases List.mem_append.mp m with left | right
  · exact base h left
  obtain ⟨t,mem,yes⟩ := List.mem_flatMap.mp right
  exact fired base (base t mem) h yes

end Receipts.Agreement

#print axioms Receipts.Agreement.decided
#print axioms Receipts.Agreement.learned
#print axioms Receipts.Agreement.available
#print axioms Receipts.Agreement.fired
#print axioms Receipts.Agreement.derived
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
