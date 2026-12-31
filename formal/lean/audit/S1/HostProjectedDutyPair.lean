import HostProjectedDutyObserver

/-! The actual printed claims at those positions entail the safety of
    reading each selected precondition on any typed argument list in
    the input domain. This implication does not assume the clauses. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw.Full
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}

theorem justified [Goal.Meaning] {d : QuestionText.Document} {ls : List Ukehi.Line}
    (pos : Position p f d ls gs) (answers : Answers p d.inventory ls) : Valid p gs := by
  intro g mem
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,all⟩ := pos
  obtain ⟨k,_,_,_,key,only,_⟩ := all j g slot
  obtain ⟨_,actual,proved⟩ := answers k (List.mem_of_getElem? key)
  cases List.cons.inj (only.symm.trans actual) |>.1
  exact proved

theorem correspondence (ok : observe bytes observer r i = some (p,f,gs)) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.fns[i]? = some f ∧ f.body.isSome = true ∧ emit p f = some gs ∧
    (∃ σ τ, Goal.start p f = some σ ∧ Goal.suppose p σ.cur none f.requires σ = some (gs,τ)) ∧
    (∃ d t ls, QuestionText.pair bytes observer r = some (d,p,t,ls) ∧
      (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧ Position p f d ls gs) ∧
    (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → @Valid m p gs ∧
      ∀ vs, Goal.Suits p f vs → Goal.Within p f vs →
        @Ordered m p (Edge.initial vs) f.requires := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨d,_,t,ls,paired,_,idx,_,yes,rfl,rfl,rfl⟩ := ok
  obtain ⟨canonical,evidence⟩ := QuestionText.certified paired
  obtain ⟨body,made,standard,_⟩ := original yes
  have pos := positioned paired idx yes
  refine ⟨evidence.decoded,evidence.canonical,idx,body,made,standard,
    ⟨d,t,ls,paired,canonical,pos⟩,evidence.model,?_⟩
  intro m follows
  letI := m
  have all := justified pos (evidence.every m follows).2.1
  exact ⟨all,fun _ => correct made all⟩

#print axioms justified
#print axioms correspondence
end Makoto.S1.HostReserve.Projected.Duty
