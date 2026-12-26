import StatsConstructorRun

/-! Independent decisions for the ordered-pair constructor fragment. The
    checker is intentionally separate from the generator. An unsupported
    body has no verdict. False postconditions yield false, even when the
    erased machine accepts the body. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def verdict (p : Program) (f : Func) : Option Bool :=
  (plan p f).map fun c =>
    decide (c.second ≤ c.first ∧ c.first = c.expectedFirst ∧ c.second = c.expectedSecond)

theorem verdict_iff [Meaning] {p : Program} {f : Func} {qs : List Question}
    (generated : goals p f = some qs) : verdict p f = some true ↔ AllValid p qs := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp generated
  have ok := checked h
  simp [verdict,h,validity_iff ok.recognized ok.left ok.right,Plan.correct]

theorem rejects [Meaning] {p : Program} {f : Func} (rejected : verdict p f = some false) :
    ∃ qs, goals p f = some qs ∧ ¬ AllValid p qs := by
  obtain ⟨c,h,_⟩ := Option.map_eq_some_iff.mp rejected
  have generated : goals p f = some c.questions := by simp [goals,h]
  exact ⟨_,generated,fun good => by cases rejected.symm.trans ((verdict_iff generated).mpr good)⟩

theorem accepts [Meaning] {p : Program} {f : Func} {fid : Nat}
    (index : p.fns[fid]? = some f) (accepted : verdict p f = some true) :
    ∃ qs out, goals p f = some qs ∧ AllValid p qs ∧
      Calls.enter p fid [] budget 3 = .success out ∧ Calls.Ensures p fid [] budget 3 out ∧
      (∃ i, f.ret = .Refined i ∧ Valid p i out.value) ∧
      ∀ clause ∈ f.ensures, satisfied out.value clause = some true := by
  obtain ⟨c,h,_⟩ := Option.map_eq_some_iff.mp accepted
  have generated : goals p f = some c.questions := by simp [goals,h]
  have good := (verdict_iff generated).mp accepted
  obtain ⟨out,run,post,iff⟩ := sound index generated
  exact ⟨_,_,generated,good,run,post,iff.mp good⟩

end Makoto.S1.Raw.Full.StatsConstructor
