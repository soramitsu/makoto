import HostMixedReceiptConsequence

/-! Propagate consequences of established guards in source order.
    A positive disjunction may be eliminated only by proving the
    target under both alternatives separately. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Agreement

def enrich (s : List Term) (h : Term) : List Term :=
  let next := learn s h
  match h with
  | .bin .imp a b =>
    if terminal s a then (Intervals.pieces b).foldl learn next else next
  | _ => next

def contradictionOf (s : List Term) (t : Term) : Bool :=
  match t with
  | .not a => terminal s a
  | .bin .eq _ _ => Consequences.check Consequences.blank false t
  | _ => false

def supports (hs : List Term) (t : Term) : Bool :=
  let s := hs.foldl enrich []
  let q := formula s t
  finish s t || s.any (contradictionOf s) || s.any (fun h => decide (formula s h = q))

def choice (hs : List Term) (t : Term) : Term → Bool
  | .bin .or a b =>
    supports (Intervals.pieces a ++ hs) t && supports (Intervals.pieces b ++ hs) t
  | _ => false

def casesFor (hs : List Term) (t : Term) : Bool :=
  supports hs t || hs.any (choice hs t)

def review (g : Obligation) : Bool :=
  let hs := (Intervals.split g).hyps
  decide (hs.length ≤ 384) && casesFor hs g.claim

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {s : List Term} {t : Term}

theorem enriched (known : TrueAt p ρ s) (yes : t.holds p ρ) : TrueAt p ρ (enrich s t) := by
  have next := learned known yes
  unfold enrich
  split
  · split
    · rename_i ok
      exact available next (Intervals.implied (yes (accepted known ok)))
    exact next
  exact next

theorem evolved {hs : List Term} (old : TrueAt p ρ s)
    (yes : TrueAt p ρ hs) : TrueAt p ρ (hs.foldl enrich s) := by
  induction hs generalizing s with
  | nil => exact old
  | cons a rest ih =>
    exact ih (enriched old (yes a (by simp))) fun h m => yes h (List.mem_cons_of_mem _ m)

theorem compatible (known : TrueAt p ρ s) (yes : t.holds p ρ)
    (ok : contradictionOf s t = true) : False := by
  unfold contradictionOf at ok
  split at ok <;> try contradiction
  · exact yes (accepted known ok)
  exact Bool.false_ne_true ((Consequences.checked Consequences.vacant ok).mp yes)

theorem supported (known : TrueAt p ρ s) (ok : supports s t = true) : t.holds p ρ := by
  have new := evolved (s := []) (fun _ m => by contradiction) known
  simp only [supports,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with (hit | ⟨h,m,bad⟩) | ⟨h,m,eq⟩
  · exact finished new hit
  · exact False.elim (compatible new (new _ m) bad)
  apply (sameTruth new _).mp
  rw [← eq]
  exact (sameTruth new _).mpr (new _ m)

theorem chosen (known : TrueAt p ρ s) {h : Term} (yes : h.holds p ρ)
    (ok : choice s t h = true) : t.holds p ρ := by
  have more : ∀ a : Term, a.holds p ρ → TrueAt p ρ (Intervals.pieces a ++ s) := by
    intro a truth x mem
    rcases List.mem_append.mp mem with left | right
    · exact Intervals.implied truth x left
    exact known x right
  unfold choice at ok
  split at ok <;> try contradiction
  obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ok
  rw [Term.holdsOr] at yes
  rcases yes with left | right
  · exact supported (more _ left) l
  exact supported (more _ right) r

theorem reviewed {g : Obligation} (yes : review g = true) : g.Valid p := by
  apply Intervals.combined
  intro _ _ known
  simp only [review,casesFor,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at yes
  rcases yes.2 with hit | ⟨h,m,pass⟩
  · exact supported known hit
  exact chosen known (known _ m) pass

end Receipts.Agreement

#print axioms Receipts.Agreement.enriched
#print axioms Receipts.Agreement.evolved
#print axioms Receipts.Agreement.compatible
#print axioms Receipts.Agreement.supported
#print axioms Receipts.Agreement.chosen
#print axioms Receipts.Agreement.reviewed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
