import HostProjectedDutyCheck
import HostMixedPrintedPair

/-! Submit a function to the actual Core and Ukehi pair checker.
    Accept the precondition obligations only when every field of the
    regenerated list matches the start of its published body. -/
namespace Makoto.S1.HostReserve.Projected.Duty
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def stamp (g : Goal.Obligation) := (g.site,g.cls,g.binders,g.hyps,g.claim)

def questions (p : Schema.Program) (i : Nat) (f : Func) : Option (List Goal.Obligation) := do
  guard f.body.isSome
  let σ ← Goal.start p f
  let _ ← Goal.suppose p σ.cur none f.requires σ
  let gs ← emit p f
  let actual ← EchoProgram.picked p f
  guard (((Discharged.publicBody (i,actual)).take gs.length).map stamp = gs.map stamp)
  return gs

def observe (bytes observer : List UInt8) (r : Coverage.Transcript.Route) (i : Nat) :
    Option (Schema.Program × Func × List Goal.Obligation) := do
  let (_,p,_,_) ← QuestionText.pair bytes observer r
  let f ← p.fns[i]?
  return (p,f,← questions p i f)

variable {p : Schema.Program} {f : Func} {gs hs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}

theorem original (ok : questions p i f = some gs) :
    f.body.isSome = true ∧ emit p f = some gs ∧
    (∃ σ τ, Goal.start p f = some σ ∧ Goal.suppose p σ.cur none f.requires σ = some (gs,τ)) ∧
    ∃ actual, EchoProgram.picked p f = some actual ∧
      (Discharged.publicBody (i,actual)).take gs.length = gs := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨_,body,σ,entry,_,τ,old,_,made,actual,read,_,eq,rfl⟩ := ok
  cases common made entry old
  refine ⟨body,made,⟨σ,τ,entry,old⟩,actual,read,?_⟩
  have back := congrArg (List.map fun k : Option Nat × Goal.Class × List Goal.Var × List Goal.Term × Goal.Term => Goal.Obligation.mk
    k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2) eq
  simpa [List.map_map,Function.comp_def,stamp] using back

def Position (p : Schema.Program) (f : Func) (d : QuestionText.Document)
    (ls : List Ukehi.Line) (gs : List Goal.Obligation) :=
  ∃ base : Nat, ∀ (j : Nat) (g : Goal.Obligation), gs[j]? = some g →
    ∃ k z, k.kind = "function" ∧ k.item = Ukehi.name f.name ∧
      d.inventory.goals[base+j]? = some k ∧ lookup ls k.id = [(k,.obligation g)] ∧
      d.printed[base+j]? = some z ∧ QuestionText.render p (k,.obligation g) = some z

theorem positioned {d : QuestionText.Document} {ls : List Ukehi.Line} {t : Packet}
    (paired : QuestionText.pair bytes observer r = some (d,p,t,ls))
    (idx : p.fns[i]? = some f) (ok : questions p i f = some gs) : Position p f d ls gs := by
  have evidence := (QuestionText.certified paired).2
  obtain ⟨body,_,_,actual,picked,span⟩ := original ok
  obtain ⟨_,_,_,_,_,hit,keys,segment⟩ :=
    QuestionText.bodyPosition evidence.identified evidence.labels idx body
  cases hit.symm.trans picked
  obtain ⟨base,all⟩ := QuestionText.contiguous evidence.identified keys segment
  refine ⟨base,?_⟩
  intro j g pos
  apply all
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rwa [← List.getElem?_take_of_lt lt,span]

#print axioms original
#print axioms positioned
end Makoto.S1.HostReserve.Projected.Duty
