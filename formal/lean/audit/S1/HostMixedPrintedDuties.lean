import HostMixedPrinted

/-! From a non-example lookup to the actual declaration under a
    valuation. Premises are supplied by position in the observer's
    binder and hypothesis lists. Duplicated hypotheses keep every
    occurrence. Text equality alone never identifies two terms. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def Given {α : Type} (xs : List α) (emit : α → Option String)
    (ys : List String) (valid : α → Prop) : Prop :=
  ∀ (j : Nat) (text : String), ys[j]? = some text →
    ∃ x, xs[j]? = some x ∧ emit x = some text ∧ valid x

theorem givenIff {α : Type} {xs : List α} {emit : α → Option String}
    {ys : List String} (ok : xs.mapM emit = some ys) (valid : α → Prop) :
    Given xs emit ys valid ↔ ∀ x ∈ xs, valid x := by
  have paired := indexed ok
  constructor
  · intro supplied x inside
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨text,atText,_⟩ := paired.indexed i _ slot
    obtain ⟨_,atX,_,good⟩ := supplied i text atText
    cases Option.some.inj (slot.symm.trans atX)
    exact good
  intro all j text atText
  have bound : j < xs.length := by
    rw [← paired.size]
    exact (List.getElem?_eq_some_iff.mp atText).choose
  have source := List.getElem?_eq_getElem bound
  obtain ⟨_,atY,printed⟩ := paired.indexed j _ source
  cases Option.some.inj (atText.symm.trans atY)
  exact ⟨_,source,printed,all _ (List.mem_of_getElem? source)⟩

def Implication [Meaning] (p : Schema.Program) (f : Func) (g : Obligation)
    (vs hs : List String) : Prop :=
  ∀ ρ : Valuation,
    Given g.binders (binder p f) vs (fun v => Fit p false v.ty (ρ v.name)) →
    Given g.hyps (expr p g.binders 512 []) hs (fun h => h.holds p ρ) →
    g.claim.holds p ρ

variable {p : Schema.Program} {t : Packet} {profile : Profile}
    {seen : Ukehi.Inventory} {ls : List Ukehi.Line} {printed : List String}

theorem implicationIff [Meaning] {f : Func} {g : Obligation} {vs hs : List String}
    (vars : g.binders.mapM (binder p f) = some vs)
    (facts : g.hyps.mapM (expr p g.binders 512 []) = some hs) :
    Implication p f g vs hs ↔ g.Valid p := by
  simp only [Implication,givenIff vars,givenIff facts,Obligation.Valid]

theorem duty [Meaning] (h : Printed p t profile seen ls printed) (yes : Answers p seen ls)
    {i : Nat} {k : Ukehi.Label} (atId : seen.goals[i]? = some k) (kind : k.kind ≠ "example") :
    ∃ f g vs hs c, lookup ls k.id = [(k,.obligation g)] ∧
      printed[i]? = some (suffix k ++ fragment vs hs c) ∧ owner p k.kind k.item = some f ∧
      g.binders.mapM (binder p f) = some vs ∧ g.hyps.mapM (expr p g.binders 512 []) = some hs ∧
      expr p g.binders 512 [] g.claim = some c ∧ Implication p f g vs hs := by
  obtain ⟨g,z,_,_,only,shown,rendered⟩ := h.atKey atId
  cases g with
  | «example» t => exact False.elim (kind (exampleText rendered).1)
  | obligation g =>
    obtain ⟨f,vs,hs,c,decl,vars,facts,claim,rfl⟩ := supplied rendered
    obtain ⟨_,accepted,truth⟩ := yes k (List.mem_of_getElem? atId)
    cases List.cons.inj (only.symm.trans accepted) |>.1
    exact ⟨f,g,vs,hs,c,only,shown,decl,vars,facts,claim,(implicationIff vars facts).mpr truth⟩

#print axioms givenIff
#print axioms implicationIff
#print axioms duty
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
