import DataErasedCompoundEvidence
import HostMixedRenderNames
import FlowTerms

/-! Regenerate the rules-2 scalar statement spelling for the public part of
    a compound proof. Unsupported binders and terms leave this check open.
    The arithmetic evidence still replays on the full original obligations. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
open Schema
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

private def binder (f : Func) (v : Var) : Option (String × Bridge.Carrier) := do
  let name ← QuestionText.role f v.role
  match v.ty with
  | .Bool => return (name,.bool)
  | .Int _ | .MathInt => return (name,.int)
  | _ => none

private def op : Goal.Op → Option (Bridge.Term → Bridge.Term → Bridge.Term)
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | .eq => some .eq | .ne => some .ne | .and => some .and | .or => some .or
  | .imp => some .imp | .iff => some .iff | _ => none

private def syntaxOf (vs : List Var) : Term → Option Bridge.Term
  | .var n => do return .var (← QuestionText.free vs n)
  | .int n => some (.int n)
  | .prop b => some (.truth b)
  | .node .Bool (.bool b) .nil => some (.bool b)
  | .bin k a b => do return (← op k) (← syntaxOf vs a) (← syntaxOf vs b)
  | .not a => do return .not (← syntaxOf vs a)
  | .neg a => do return .neg (← syntaxOf vs a)
  | .bnot a => do return .bnot (← syntaxOf vs a)
  | .test false a => do return .decide (← syntaxOf vs a)
  | .ite c a b => do return .ite (← syntaxOf vs c) (← syntaxOf vs a) (← syntaxOf vs b)
  | _ => none

def statement (f : Func) (key : String) (g : Obligation) : Option Bridge.Goal := do
  let cls := if g.cls == .lemmaLaw then "lemma" else Receipts.word g.cls
  let out : Bridge.Goal := ⟨key,cls,← g.binders.mapM (binder f),
    ← g.hyps.mapM (syntaxOf g.binders),← syntaxOf g.binders g.claim⟩
  guard (out.wellFormed true)
  return out

def series (f : Func) (name : List Receipts.Key → Obligation → String)
    (gs : List Obligation) : Option (List Bridge.Goal) :=
  gs.zipIdx.mapM fun (g,i) =>
    statement f (name ((gs.take i).map Receipts.key).reverse g) g

structure Questions where
  lemmas : List (List Bridge.Goal)
  functions : List (List Bridge.Goal)

def Questions.all (q : Questions) := q.lemmas.flatten ++ q.functions.flatten

def printable (p : Program) : Prop :=
  p.types = [] ∧ p.consts = [] ∧ p.specFns = [] ∧ p.examples = []

def questions (p : Program) (rows : Rows) : Option Questions := do
  guard (p.types.isEmpty && p.consts.isEmpty && p.specFns.isEmpty && p.examples.isEmpty)
  let ds ← p.lemmas.zipIdx.mapM fun (l,i) => do
    series (LemmaQuestions.asFunc l) (SourceProof.lemmaName l) (← LemmaQuestions.goals p i)
  let fs ← (SourceProof.regular rows).mapM fun (i,gs) => do
    let f ← p.fns[i]?
    series f (Receipts.identifier f) gs
  return ⟨ds,fs⟩

theorem supported {p : Program} {rows : Rows} {q : Questions}
    (ok : questions p rows = some q) : printable p := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨_,⟨⟨⟨types,consts⟩,specs⟩,ex⟩,_⟩ := ok
  exact ⟨types,consts,specs,ex⟩

theorem generated {f : Func} {name : List Receipts.Key → Obligation → String}
    {gs : List Obligation} {out : List Bridge.Goal} (ok : series f name gs = some out) :
    out.length = gs.length ∧ ∀ i g, gs[i]? = some g →
      ∃ line, out[i]? = some line ∧
        statement f (name ((gs.take i).map Receipts.key).reverse g) g = some line := by
  unfold series at ok
  generalize parse : (fun (x : Obligation × Nat) =>
    statement f (name ((gs.take x.2).map Receipts.key).reverse x.1) x.1) = parseOne
  have hit : gs.zipIdx.mapM parseOne = some out := by rw [← parse]; exact ok
  have each : ∀ {xs : List (Obligation × Nat)} {ys : List Bridge.Goal},
      xs.mapM parseOne = some ys →
      ys.length = xs.length ∧ ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ parseOne x = some y := by
    intro xs ys seen
    induction xs generalizing ys with
    | nil =>
      cases Option.some.inj seen
      simp
    | cons x xs ih =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at seen
      obtain ⟨y,atX,rest,more,rfl⟩ := seen
      obtain ⟨length,reads⟩ := ih more
      refine ⟨by simp [length],fun i z atZ => ?_⟩
      cases i with
      | zero =>
        cases Option.some.inj atZ
        exact ⟨_,rfl,atX⟩
      | succ i => exact reads i z atZ
  obtain ⟨len,reads⟩ := each hit
  refine ⟨by simpa using len,fun i g found => ?_⟩
  obtain ⟨line,inside,made⟩ := reads i (g,i) (by simp [List.getElem?_zipIdx,found])
  rw [← parse] at made
  exact ⟨line,inside,made⟩

#print axioms supported
#print axioms generated
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Release
