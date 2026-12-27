import HostEchoLockStep
import EchoWorkerService

/-! The worker resumes just past WithLock. The short-write exit reaches
    the closing suffix directly. Otherwise the outer loop decides whether
    this worker has another round at its original one-million bound. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def guardValue : Schema.Rvalue := .Binary .Lt (.Copy 6) (.Const (.Int "1000000" .U64))
def header (sp : Span) : Block := [⟨.Let 7 guardValue,4,sp⟩]
def jump (sp : Span) : Block := [⟨.Break 0,49,sp⟩]
def test (sp : Span) : StmtKind := .If (.Copy 18) (jump sp) []

def inspect (x : Point) : Option (Span × Span × Span) :=
  match x.loop.head,x.loop.cond,x.loop.body[17]?,x.loop.body[18]? with
  | [⟨.Let 7 (.Binary .Lt (.Copy 6) (.Const (.Int "1000000" .U64))),4,a⟩],
    .Copy 7,some (Stmt.mk (.If (.Copy 18) [⟨.Break 0,49,c⟩] []) 48 b),none => some (a,b,c)
  | _,_,_,_ => none

structure Shape (x : Point) (a b c : Span) : Prop where
  head : x.loop.head = header a
  read : x.loop.cond = .Copy 7
  testAt : x.loop.body[17]? = some ⟨test c,48,b⟩
  last : x.loop.body[18]? = none

def cost (stopped : Bool) : Nat := if stopped then 2 else 3
def choices (stopped more : Bool) : List Advice :=
  if stopped then [{condition := true},{}]
  else [{},{},{},{},{},{},{},{condition := more}]

def afterLock (x : Point) : Spine Window := .block ⟨x.loop.body,17⟩ :: x.tail
def destination (x : Point) (again : Bool) : Spine Window :=
  if again then .block (machine.start x.loop.body) :: x.tail else [.block ⟨x.body,4⟩]

def advance (s : Config Window) (x : Point) (stopped more : Bool) : Config Window :=
  {s with live := {s.live with stack := destination x (!stopped && more),waited := false},ticks := s.ticks + cost stopped}

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt} {next : Window}
  {a b c : Span} {s : Config Window} {budget : Budget}

theorem inspected (ok : inspect x = some (a,b,c)) : Shape x a b c := by
  unfold inspect at ok
  split at ok <;> cases ok
  exact ⟨by assumption,by assumption,by assumption,by assumption⟩

theorem cursor (site : EchoLockStep.Site p f x stmt next) :
    next = ⟨x.loop.body,17⟩ ∧ f.body = some x.body := by
  have found := site.fetched
  simp only [machine,Raw.advance,Point.cur,Option.map_eq_some_iff] at found
  obtain ⟨_,_,e⟩ := found
  cases e
  refine ⟨rfl,?_⟩
  have point := site.place
  simp only [position,Option.bind_eq_bind,Option.bind_eq_some_iff] at point
  obtain ⟨body,read,w,_,h⟩ := point
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  exact read

theorem control (shape : Shape x a b c) (atTest : s.live.stack = afterLock x)
    (p : Schema.Program) (stopped more : Bool) (within : s.ticks + cost stopped ≤ budget.steps) :
    run machine p budget s (choices stopped more) = (.running,advance s x stopped more) := by
  have t1 : ¬ s.ticks + 1 > budget.steps := by unfold cost at within; split at within <;> omega
  have t2 : ¬ s.ticks + 1 + 1 > budget.steps := by unfold cost at within; split at within <;> omega
  cases stopped with
  | true =>
    simp [choices,run,Raw.step,dispatch,atTest,afterLock,machine,Raw.advance,shape.testAt,fetch,
      locking,t1,t2,test,plan,act,moving,Config.set,continuing,jump,Raw.unwind,Point.tail,
      advance,cost,destination]
  | false =>
    have t3 : ¬ s.ticks + 1 + 1 + 1 > budget.steps := by
      change s.ticks + 3 ≤ budget.steps at within
      omega
    cases more <;>
      simp [choices,run,Raw.step,dispatch,atTest,afterLock,machine,Raw.advance,shape.testAt,shape.last,
        shape.head,fetch,locking,t1,t2,t3,test,plan,act,moving,Config.set,continuing,Point.tail,
        advance,cost,destination,phaseStep,header,atom]

#print axioms control
end Makoto.S1.HostLive.EchoExit
