import HostProjectedEnsureContract

/-! Locate the complete declaration segment in the original Ukehi
    body. Every binder, premise, claim and site must agree in order. -/
namespace Makoto.S1.HostReserve.Projected.Ensure
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : WindowsContracts.Route}

def questions (p : Schema.Program) (i : Nat) (f : Func) : Option (List Goal.Obligation) := do
  guard f.body.isSome
  let gs ← emit p f
  let actual ← EchoProgram.picked p f
  guard (((Discharged.publicBody (i,actual)).take gs.length).map Duty.stamp = gs.map Duty.stamp)
  return gs

def observe (bytes observer : List UInt8) (r : Coverage.Transcript.Route) (i : Nat) :
    Option (Schema.Program × Func × List Goal.Obligation) := do
  let (_,p,_,_) ← QuestionText.pair bytes observer r
  let f ← p.fns[i]?
  return (p,f,← questions p i f)

theorem positioned {d : QuestionText.Document} {ls : List Ukehi.Line} {t : Packet}
    {route : Coverage.Transcript.Route}
    (paired : QuestionText.pair bytes observer route = some (d,p,t,ls))
    (idx : p.fns[i]? = some f) (ok : questions p i f = some gs) :
    f.body.isSome = true ∧ emit p f = some gs ∧ Duty.Position p f d ls gs := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,body,rows,made,actual,read,_,eq,rfl⟩ := ok
  have span : (Discharged.publicBody (i,actual)).take rows.length = rows := by
    have back := congrArg (List.map fun k :
        Option Nat × Goal.Class × List Goal.Var × List Goal.Term × Goal.Term =>
      Goal.Obligation.mk k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2) eq
    simpa [List.map_map,Function.comp_def,Duty.stamp] using back
  have evidence := (QuestionText.certified paired).2
  obtain ⟨_,_,_,_,_,hit,keys,segment⟩ :=
    QuestionText.bodyPosition evidence.identified evidence.labels idx body
  cases hit.symm.trans read
  obtain ⟨base,all⟩ := QuestionText.contiguous evidence.identified keys segment
  refine ⟨body,made,base,?_⟩
  intro j g pos
  apply all
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rwa [← List.getElem?_take_of_lt lt,span]

theorem correspondence {route : Coverage.Transcript.Route}
    (ok : observe bytes observer route i = some (p,f,gs)) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.fns[i]? = some f ∧ f.body.isSome = true ∧ emit p f = some gs ∧ Goal.contract p f = some gs ∧
    (∃ d t ls, QuestionText.pair bytes observer route = some (d,p,t,ls) ∧
      (∀ doc, QuestionText.Represents observer doc ↔ doc = d) ∧ Duty.Position p f d ls gs) ∧
    (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → @Duty.Valid m p gs ∧
      ∀ args store value, State p f args store value → @Goal.Requires m p f args →
        @Ordered m p (view f args store value) f.ensures := by
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨d,_,t,ls,paired,_,idx,_,yes,rfl,rfl,rfl⟩ := ok
  obtain ⟨canonical,evidence⟩ := QuestionText.certified paired
  obtain ⟨body,made,pos⟩ := positioned paired idx yes
  refine ⟨evidence.decoded,evidence.canonical,idx,body,made,declaration made,
    ⟨d,t,ls,paired,canonical,pos⟩,evidence.model,?_⟩
  intro m follows
  letI := m
  have all := Duty.justified pos (evidence.every m follows).2.1
  exact ⟨all,fun _ _ _ => contract made all⟩

#print axioms positioned
#print axioms correspondence
end Makoto.S1.HostReserve.Projected.Ensure
