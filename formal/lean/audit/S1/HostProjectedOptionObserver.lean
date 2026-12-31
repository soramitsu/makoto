import HostProjectedOptionContract

/-! Locate the generated obligations at the actual declaration
    rows. Reconstruct recursive entry information independently from
    these same Core bytes and identify the decoded programs. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}

open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications.Demands

def questions (p : Schema.Program) (i : Nat) (f : Func) : Option (List Goal.Obligation) := do
  guard f.body.isSome
  let gs ← emit p f
  let actual ← EchoProgram.picked p f
  guard (((Discharged.publicBody (i,actual)).take gs.length).map Duty.stamp = gs.map Duty.stamp)
  return gs

def ids : Coverage.Transcript.Route → List Nat
  | .ordinary _ => []
  | .parent => [10]

def eligible (i : Nat) : Coverage.Transcript.Route → Bool
  | .ordinary _ => true
  | .parent => decide (i ∈ HostReserve.VC.Package.Echo.ordinary)

def verify (bytes observer : List UInt8) (r : Coverage.Transcript.Route) (i : Nat) :
    Option (Schema.Program × Func × List Goal.Obligation) := do
  let (_,p,_,_) ← QuestionText.pair bytes observer r
  let f ← p.fns[i]?
  guard (eligible i r && Ensure.supported f.ret && f.requires.all (fun c => Refinements.ordinary c.prop))
  let gs ← questions p i f
  let _ ← Typed.Roots.check bytes (ids r)
  return (p,f,gs)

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

theorem decoded {is : List Nat} {table : Table} (ok : Typed.Roots.check bytes is = some (p,table)) :
    Raw.decodeAll bytes = some p ∧ LoanLengths.scan p = true := by
  have typed := (Typed.Roots.inspected ok).1
  have demands := (Typed.inspected typed).1
  have bounds := (Specifications.Demands.inspected demands).1
  have specs := Specifications.Bounds.inspected bounds
  exact ⟨(Goal.WindowsMeaning.inspected (Specifications.inspected specs.1).1).1,specs.2.2.1⟩

#print axioms positioned
#print axioms decoded
end Makoto.S1.HostReserve.Projected.OptionCases
