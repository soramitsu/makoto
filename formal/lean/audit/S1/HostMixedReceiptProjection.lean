import HostMixedReceiptLengths

/-! Rebuild a sufficient arithmetic question. Positive equalities between
    whole sequences imply length equalities. Never perform this projection
    in a conclusion or under a negation. A forgotten hypothesis makes a
    stronger question, and extra sign facts come from actual list lengths.
    Compare Ctx::hypothesis and translate in native_proof/lower.rs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lengths

def sequence : Schema.Ty → Bool
  | .Array .. | .Slice .. => true
  | _ => false

def sequenceInput : Term → Bool
  | .var (.free _ ty) => sequence ty
  | _ => false

def positive : Term → Option Term
  | .bin .eq a b =>
    if sequenceInput a && sequenceInput b then some (.bin .eq (.len a) (.len b)) else none
  | _ => none

theorem consequence [Meaning] {p : Schema.Program} {ρ : Valuation} {h t : Term}
    (pos : positive h = some t) (given : h.holds p ρ) : t.holds p ρ := by
  unfold positive at pos
  split at pos <;> try contradiction
  split at pos <;> try contradiction
  cases Option.some.inj pos
  simp only [Term.holdsEq] at given ⊢
  simp only [Term.valLen,given]

def usable (xs : List Var) (t : Term) : Option Term :=
  (rewrite xs t).filter fun h => (Raw.Full.Goal.Cert.formula (xs.zipIdx.map shift) id 32 h).isSome

def choosePremise (xs : List Var) (h : Term) : Option Term :=
  match usable xs h with
  | some t => some t
  | none => (positive h).bind (usable xs)

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {xs : List Var} {h t : Term}

theorem kept (kept : usable xs h = some t)
    (yes : h.holds p ρ) : t.holds p (project xs ρ) := by
  have mapped : rewrite xs h = some t := (Option.filter_eq_some_iff.mp kept).1
  unfold Term.holds
  rw [preserved mapped]
  exact yes

theorem chosen (pick : choosePremise xs h = some t)
    (yes : h.holds p ρ) : t.holds p (project xs ρ) := by
  unfold choosePremise at pick
  split at pick
  · cases Option.some.inj pick
    exact kept (by assumption) yes
  obtain ⟨_,pos,read⟩ := Option.bind_eq_some_iff.mp pick
  exact kept read (consequence pos yes)

def sign (x : Var × Nat) : Term :=
  .bin .le (.int 0) (.var (.free (2*x.2+1) .MathInt))

def facts (xs : List Var) : List Term :=
  ((xs.zipIdx.filter fun x => sequence x.1.ty).map sign).reverse

theorem nonnegative (mem : t ∈ facts xs) : t.holds p (project xs ρ) := by
  obtain ⟨⟨x,i⟩,inside,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
  have pos := List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp inside).1
  simp only [sign,Term.holdsLe,Term.valInt,Term.valVar,odd pos,Image.numInt]
  exact Int.natCast_nonneg _

def convert (addSigns : Bool) (g : Obligation) : Option Obligation := do
  let c ← rewrite g.binders g.claim
  let hs := g.hyps.filterMap (choosePremise g.binders)
  let signs := if addSigns then facts g.binders else []
  return {g with binders := g.binders.zipIdx.map shift, hyps := signs ++ hs, claim := c}

theorem valid {g h : Obligation} {b : Bool}
    (made : convert b g = some h) (ok : h.Valid p) : g.Valid p := by
  simp only [convert,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
  obtain ⟨c,claim,rfl⟩ := made
  intro ρ bound hyps
  have proof : c.holds p (project g.binders ρ) := by
    refine ok (project g.binders ρ) (all bound) ?_
    intro t mem
    rcases List.mem_append.mp mem with added | kept
    · split at added
      · exact nonnegative added
      contradiction
    obtain ⟨old,was,pick⟩ := List.mem_filterMap.mp kept
    exact chosen pick (hyps old was)
  unfold Term.holds at proof
  rw [preserved claim] at proof
  exact proof

end Receipts.Lengths

#print axioms Receipts.Lengths.consequence
#print axioms Receipts.Lengths.kept
#print axioms Receipts.Lengths.chosen
#print axioms Receipts.Lengths.nonnegative
#print axioms Receipts.Lengths.valid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
