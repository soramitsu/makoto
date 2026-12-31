import HostProjectedFieldsViews

/-! Pair each checked function with its whole public body. The
    original coercions are preserved in Core, and the released rows
    keep their original order, binders, premises, claims and sites. -/
namespace Makoto.S1.HostReserve.Projected.Fields
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {selected : List Nat}
open Goal.WindowsMeaning

def accepts (p : Schema.Program) (r : Coverage.Transcript.Route) (i : Nat) :=
  OptionCases.eligible i r && p.fns[i]?.any fun f =>
    f.body.isSome && Ensure.supported f.ret && Refinements.body p (OptionCases.ids r) i f &&
      clauses p f

def verify (bytes observer : List UInt8) (r : Coverage.Transcript.Route)
    (selected : List Nat) : Option Schema.Program := do
  let (_,p,_,_) ← QuestionText.pair bytes observer r
  guard (!selected.isEmpty && LoanLengths.scan p && selected.all (accepts p r))
  return p

theorem positioned {d : QuestionText.Document} {ls : List Ukehi.Line} {packet : Packet}
    (paired : QuestionText.pair bytes observer r = some (d,p,packet,ls))
    (idx : p.fns[i]? = some f) (body : f.body.isSome = true) :
    ∃ rows, EchoProgram.picked p f = some rows ∧
      Duty.Position p f d ls (Discharged.publicBody (i,rows)) := by
  have source := (QuestionText.certified paired).2
  obtain ⟨_,_,_,_,_,pick,keys,segment⟩ :=
    QuestionText.bodyPosition source.identified source.labels idx body
  obtain ⟨start,all⟩ := QuestionText.contiguous source.identified keys segment
  exact ⟨_,pick,start,all⟩

theorem slot {d : QuestionText.Document} {ls : List Ukehi.Line} {packet : Packet}
    {m : Goal.Meaning}
    (paired : QuestionText.pair bytes observer r = some (d,p,packet,ls))
    (allowed : OptionCases.eligible i r = true) (law : Goal.Follows p m) :
    ∀ next, @HostReserve.VC.Package.slot m HostReserve.VC.Bound.verified p next i := by
  letI := m
  cases r with
  | ordinary _ =>
    have model := (QuestionText.closed (QuestionText.paired.mp paired).2).every m law
    exact fun next => model.calls next i
  | parent =>
    have boundary := (QuestionText.echo (QuestionText.paired.mp paired).2).1 m law
    exact fun next => (boundary.executed next i (of_decide_eq_true allowed)).2

#print axioms positioned
#print axioms slot
end Makoto.S1.HostReserve.Projected.Fields
