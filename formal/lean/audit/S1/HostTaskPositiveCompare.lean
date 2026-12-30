import HostTaskPositiveFired

/-! A completed count at least as large as the accepted count reaches
    break. Any smaller reading reaches the no-deadline park. The branch
    does not alter the host tape, registry handles or allocation state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

variable {done : Bool}

def loadedAt (q : Start) : Option Int := do
  let some (Raw.Full.Value.node (.number x .U64) []) := (store q).locals[46]? | none
  guard (decide (0 ≤ x ∧ x < 2^64))
  return x

def checkSites (done : Bool) : List Nat := if done then [69,70] else [69,70,0]

def target (done : Bool) : Nat × StmtKind :=
  if done then (71,.Break 0)
  else (72,.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [])

def blocked (u : Start) (done : Bool) : Bool :=
  match u.ctrl.live.stack with
  | .block w :: _ =>
    match done,Raw.machine.fetch w with
    | true,some (⟨.Break 0,71,_⟩,_) => true
    | false,some (⟨.Call (some 48) (.Fn 37)
        [.Value (.Const (.Int "18446744073709551615" .U64))] [],72,_⟩,_) => true
    | _,_ => false
  | _ => false

def compareAt (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option (Bool × Start) := do
  guard (active q && place Raw.machine q.ctrl.live.stack == 69)
  let a ← reached q
  let x ← loadedAt q
  let done := decide (x ≥ a.count)
  let f ← p.fns[10]?
  let u ← steps b p f (checkSites done) q
  guard (active u && same u a && u.ctrl.ticks == q.ctrl.ticks + 2 &&
    (store u).locals[46]? == some (EchoCounter.word x) &&
    (store u).locals[47]? == some (bit done) && blocked u done)
  return (done,u)

theorem polled (ok : loadedAt q = some x) :
    (store q).locals[46]? = some (EchoCounter.word x) ∧ 0 ≤ x ∧ x < 2^64 := by
  unfold loadedAt at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,decide_eq_true_eq] at ok
  obtain ⟨_,bounds,rfl⟩ := ok
  exact ⟨by assumption,bounds⟩

structure Comparison (p : Schema.Program) (b : Raw.Budget) (q : Start) (done : Bool) (u : Start) :
    Prop where
  on : active q = true
  input : place Raw.machine q.ctrl.live.stack = 69
  decision : ∃ a x, Met q a ∧ same u a = true ∧ 0 ≤ x ∧ x < 2^64 ∧
    (store q).locals[46]? = some (EchoCounter.word x) ∧
    (store u).locals[46]? = some (EchoCounter.word x) ∧
    (store u).locals[47]? = some (bit done) ∧ done = decide (x ≥ a.count)
  path : ∃ f, p.fns[10]? = some f ∧ runPathAt b p f (checkSites done) q = some u
  kept : Kept q u
  final : active u = true
  time : u.ctrl.ticks = q.ctrl.ticks + 2
  code : ∃ w rest loc next, u.ctrl.live.stack = .block w :: rest ∧
    Raw.machine.fetch w = some (⟨(target done).2,(target done).1,loc⟩,next)

theorem compared (ok : compareAt p b q = some (done,u)) : Comparison p b q done u := by
  simp only [compareAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨on,at69⟩,a,bound,x,read,f,fn,_,ran,_,
    ⟨⟨⟨⟨⟨last,same⟩,time⟩,word⟩,flag⟩,site⟩,rfl,rfl⟩ := ok
  obtain ⟨old,lo,hi⟩ := polled read
  obtain ⟨trace,kept⟩ := walked ran
  refine ⟨on,at69,⟨a,x,met bound,same,lo,hi,old,word,flag,rfl⟩,
    ⟨f,fn,trace⟩,kept,last,time,?_⟩
  unfold blocked at site
  split at site <;> try contradiction
  rename_i w rest stack
  split at site <;> try contradiction
  · rename_i loc next done ok
    exact ⟨w,rest,loc,next,stack,by rw [done]; exact ok⟩
  · rename_i loc next done ok
    exact ⟨w,rest,loc,next,stack,by rw [done]; exact ok⟩

theorem Comparison.traced (h : Comparison p b q done u) (frame : q.aux = fixed)
    (o : Heap.Oracle) :
    ∃ f, p.fns[10]? = some f ∧ RouteAt b p f o (checkSites done) q u := by
  obtain ⟨f,fn,ran⟩ := h.path
  exact ⟨f,fn,tracedAt frame (separate frame (vacantOf h.on)) ran o⟩

#print axioms polled
#print axioms compared
#print axioms Comparison.traced

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
