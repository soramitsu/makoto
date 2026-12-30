import HostMixedRenderTerm
import DataSpecQuestions
import DataLemmaQuestions

/-! Rebuild all three components of the observer row. The caller
    separately checks its identifier and declaration class. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def fragment (binders hypotheses : List String) (claim : String) :=
  "[" ++ " ".intercalate binders ++ "] [" ++ " ".intercalate hypotheses ++ "] " ++ claim

def body (p : Schema.Program) (f : Func) (g : Obligation) : Option String := do
  let vars ← g.binders.mapM (binder p f)
  let term := expr p g.binders 512 []
  let hs ← g.hyps.mapM term
  return fragment vars hs (← term g.claim)

def ground (p : Schema.Program) (t : Term) : Option String := do
  return fragment [] [] (← expr p [] 512 [] t)

def owner (p : Schema.Program) (kind item : String) : Option Func := do
  let full (q : QName) := q.modName ++ "::" ++ q.name
  match kind with
  | "spec_fn" =>
    let [s] := p.specFns.filter (fun s => full s.name == item) | none
    return SpecQuestions.asFunc s
  | "lemma" =>
    let [l] := p.lemmas.filter (fun l => full l.name == item) | none
    return LemmaQuestions.asFunc l
  | "function" =>
    let [f] := p.fns.filter (fun f => f.body.isSome && full f.name == item) | none
    return f
  | _ => none

variable {p : Schema.Program} {f : Func} {g : Obligation} {text : String}

theorem splitBody (ok : body p f g = some text) :
    ∃ vs hs c, g.binders.mapM (binder p f) = some vs ∧
      g.hyps.mapM (expr p g.binders 512 []) = some hs ∧
      expr p g.binders 512 [] g.claim = some c ∧ text = fragment vs hs c := by
  simp only [body,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨vs,first,hs,middle,c,last,rfl⟩ := ok
  exact ⟨vs,hs,c,first,middle,last,rfl⟩

theorem splitGround {t : Term} (ok : ground p t = some text) :
    ∃ c, expr p [] 512 [] t = some c ∧ text = fragment [] [] c := by
  simp only [ground,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨c,yes,rfl⟩ := ok
  exact ⟨c,yes,rfl⟩

#print axioms splitBody
#print axioms splitGround
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
