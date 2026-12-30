import HostProjectedCalleeAdvance

/-! The source tracker follows actual fetched operations and the
    implicit test at a loop header. Reuse any proven local bounds rule. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {st : Stack}

def transition (p : Schema.Program) (st : Stack) : Spine Window → Stack
  | .block w::_ =>
    match machine.fetch w with
    | some (stmt,_) => action p st stmt.kind
    | none => st
  | .loop l .head _::_ => {st with active := Post.pull st.active (Post.testing l.cond)}
  | _ => st

theorem branch (held : Valid args m.host.calls st)
    (ok : (engine obs oracle).branch m o = .ok d) :
    Valid args d.data.host.calls {st with active := Post.pull st.active (Post.testing o)} := by
  refine ⟨Post.transfer held.1 (Post.test (oracle := oracle) ok),?_⟩
  obtain ⟨_,ran,_,eq⟩ := source (m := m) (x := Calls.branch m.host.calls o) ok
  simp only [Calls.branch,bindOk,reqOk,pureOk] at ran
  obtain ⟨_,_,_,_,rfl⟩ := ran
  rw [eq]
  exact held.2

theorem transitionValid (held : Valid args m.host.calls st)
    (ok : effectAt machine (engine obs oracle) p root m stack = .ok d) :
    Valid args d.data.host.calls (transition p st stack) := by
  cases stack with
  | nil => contradiction
  | cons phase tail =>
    cases phase with
    | loop l stage first =>
      cases stage with
      | head => exact branch (oracle := oracle) (o := l.cond) held ok
      | top | body => cases ok; exact held
    | block w =>
      rw [effectAt] at ok
      cases found : machine.fetch w with
      | none =>
        rw [found] at ok
        cases ok
        simpa [transition,found] using held
      | some pair =>
        rw [found] at ok
        simp only [transition,found]
        exact kept (oracle := oracle) (op := pair.1.kind) held ok

variable {α : Type} (T : Lengths.Tracker α) {facts : α × Stack}

def nextFacts (p : Schema.Program) (facts : α × Stack) (stack : Spine Window) : α × Stack :=
  (T.nextFacts p facts.1 stack,transition p facts.2 stack)

def Known (args : List Full.Value) (s : Calls.State) (facts : α × Stack) :=
  T.valid s.live.store facts.1 ∧ Valid args s facts.2

def guardAt (p : Schema.Program) (f : Func) (c : Config Window) (facts : α × Stack) :=
  T.check p c facts.1 || Rows.selects p f c facts.2.active

theorem noBounds [meaning : Goal.Meaning] (admits : Goal.Requires p root a.args)
    (ready : CallsFlow.Ready p ids root a c m)
    (held : Known T a.args m.host.calls facts) (checked : guardAt T p root c facts = true) :
    ¬ Flow.Bad c m := by
  rcases Bool.or_eq_true_iff.mp checked with old|extra
  · exact T.safe ready held.1 old
  exact Rows.covered ready ⟨p,a.args,meaning,admits,held.2.1⟩ extra

theorem keep (held : Known T args m.host.calls facts)
    (ok : effectAt machine (engine obs oracle) p root m stack = .ok d) :
    Known T args d.data.host.calls (nextFacts T p facts stack) :=
  ⟨T.keep held.1 ok,transitionValid held.2 ok⟩

#print axioms branch
#print axioms transitionValid
#print axioms noBounds
#print axioms keep
end Makoto.S1.HostReserve.Projected.Callee
