import HostMixedRenderRows
import HostMixedBoundModels

/-! Compare the ordered `text` fields from real_goals.rs and
    data_goal.rs. The checked identifier supplies the site, class
    and ordinal. No parsing of proposed syntax into evidence. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def suffix (k : Ukehi.Label) := (k.id.drop k.item.length).toString ++ " "

def content (p : Schema.Program) (k : Ukehi.Label) : Ukehi.Claim → Option String
  | .obligation g => do body p (← owner p k.kind k.item) g
  | .example t => do
    guard (k.kind = "example")
    ground p t

def render (p : Schema.Program) (line : Ukehi.Line) : Option String := do
  guard (line.1.id.startsWith (line.1.item ++ "#"))
  return suffix line.1 ++ (← content p line.1 line.2)

def matchesText (expected observed : List String) : Bool := decide (expected = observed)

def compareText (p : Schema.Program) (ls : List Ukehi.Line) (printed : List String) : Bool :=
  (ls.mapM (render p)).any fun xs => matchesText xs printed

variable {p : Schema.Program} {ls : List Ukehi.Line} {printed other : List String}
    {k : Ukehi.Label} {g : Obligation} {term : Term} {z : String}

theorem matched : compareText p ls printed = true ↔ ls.mapM (render p) = some printed := by
  simp [compareText,Option.any_eq_true,matchesText]

theorem unique (yes : compareText p ls printed = true) (different : printed ≠ other) :
    compareText p ls other = false := by
  simp [compareText,matched.mp yes,matchesText,different]

theorem supplied (ok : render p (k,.obligation g) = some z) :
    ∃ f vs hs c, owner p k.kind k.item = some f ∧
      g.binders.mapM (binder p f) = some vs ∧
      g.hyps.mapM (expr p g.binders 512 []) = some hs ∧
      expr p g.binders 512 [] g.claim = some c ∧ z = suffix k ++ fragment vs hs c := by
  simp only [render,content,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨f,fromOwner,part⟩,rfl⟩ := ok
  obtain ⟨vs,hs,c,vars,hypotheses,claim,rfl⟩ := splitBody part
  exact ⟨f,vs,hs,c,fromOwner,vars,hypotheses,claim,rfl⟩

theorem exampleText (ok : render p (k,.example term) = some z) :
    k.kind = "example" ∧ ∃ c, expr p [] 512 [] term = some c ∧
      z = suffix k ++ fragment [] [] c := by
  simp only [render,content,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,⟨_,kind,part⟩,rfl⟩ := ok
  obtain ⟨c,good,rfl⟩ := splitGround part
  exact ⟨kind,c,good,rfl⟩

structure Printed (p : Schema.Program) (t : Packet) (profile : Profile)
    (seen : Ukehi.Inventory) (ls : List Ukehi.Line) (printed : List String) : Prop where
  bound : Aligned p t profile seen ls
  output : Series ls (render p) (fun _ => True) printed

variable {t : Packet} {profile : Profile} {seen : Ukehi.Inventory}
    (h : Printed p t profile seen ls printed)
include h

theorem Printed.size : printed.length = seen.goals.length := by
  rw [h.output.size,← h.bound.labels,List.length_map]

theorem Printed.atKey {i : Nat} (pos : seen.goals[i]? = some k) :
    ∃ g z, (published t)[i]? = some g ∧ ls[i]? = some (k,g) ∧
      lookup ls k.id = [(k,g)] ∧ printed[i]? = some z ∧ render p (k,g) = some z := by
  obtain ⟨g,claim,line,alone⟩ := h.bound.byIndex pos
  obtain ⟨z,found,exactText⟩ := h.output.indexed i _ line
  exact ⟨g,z,claim,line,alone,found,exactText⟩

#print axioms matched
#print axioms unique
#print axioms supplied
#print axioms exampleText
#print axioms Printed.size
#print axioms Printed.atKey
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
