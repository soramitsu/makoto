import HostMixedReaderLocals

/-! Decode the connection_limit call and both adjacent copies in
    main. The second verified environment reader runs on exactly the
    world and remaining tape returned by the first reader. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader
variable {p : Schema.Program} {obs : Machine.Obs} {f g : Schema.Func}
    {b u : Raw.Budget} {c z : Raw.Config Raw.Window}
    {s : Machine.Memory obs} {o : Heap.Oracle} {n k : Nat}
    {up : Calls.Nest.Parent} {m : Calls.State}
    {d : Machine.Change obs} {out : Machine.Nest.AnswerOf Raw.Window obs}

namespace Limit
variable {bs : List UInt8} {req : HostBox.Request obs} {r : Sample obs}

def copyPort : StmtKind := .Let 1 (.Use (.Copy 0))
def invoke : StmtKind := .Call (some 2) (.Fn 9) [] []
def copyLimit : StmtKind := .Let 3 (.Use (.Copy 2))

structure Header where
  left : Nat
  leftSpan : Span
  call : Nat
  callSpan : Span
  right : Nat
  rightSpan : Span
  next : Stmt
  tail : Raw.Block

def Header.block (x : Header) : Raw.Block :=
  ⟨copyPort,x.left,x.leftSpan⟩ :: ⟨invoke,x.call,x.callSpan⟩ ::
    ⟨copyLimit,x.right,x.rightSpan⟩ :: x.next :: x.tail

def decode : Raw.Block → Option Header
  | ⟨.Let 1 (.Use (.Copy 0)),a,i⟩ :: ⟨.Call (some 2) (.Fn 9) [] [],b,j⟩ ::
      ⟨.Let 3 (.Use (.Copy 2)),c,k⟩ :: d :: rest => some ⟨a,i,b,j,c,k,d,rest⟩
  | _ => none

theorem decoded {code : Raw.Block} {x : Header} (ok : decode code = some x) :
    code = x.block := by
  unfold decode at ok
  split at ok <;> try contradiction
  cases ok
  rfl

def checks (p : Schema.Program) :=
  Reader.checks p &&
    (p.fns[10]?.any fun f => slots f && f.body.any fun code => (decode code.tail).isSome) &&
    EchoParent.nullary p 9 && p.fns[9]?.any (fun g => typed p g (fresh g))

structure Second (obs : Machine.Obs) where
  header : Header
  reader : Schema.Func
  code : Raw.Block
  steps : Nat
  fuel : Nat
  answer : Machine.Nest.AnswerOf Raw.Window obs

def budget (r : Sample obs) (x : Second obs) : Raw.Budget := ⟨x.steps,r.budget.depth⟩

def start (r : Sample obs) (x : Second obs) : Machine.Memory obs :=
  let env := r.answer.memory
  ⟨Calls.boot x.reader 9 (fresh x.reader) (budget r x) env.calls.input,env.world,env.tape⟩

structure Parsed (p : Schema.Program) (r : Sample obs) (x : Second obs) : Prop where
  tail : r.rest = x.header.block
  fn : p.fns[9]? = some x.reader
  body : x.reader.body = some x.code
  run : drive Raw.machine (Machine.engine obs) p x.reader (budget r x) x.fuel
    ⟨Raw.start Raw.machine 9 x.code,[],0⟩ (start r x) = .success x.answer
  word : IntegerEntry.integer .U64 x.answer.value

theorem layout (h : Ran p req r) (ok : checks p = true) :
    Reader.checks p = true ∧ slots r.parent = true ∧ (∃ header, r.rest = Header.block header) ∧
    EchoParent.nullary p 9 = true := by
  simp only [checks,Bool.and_eq_true,h.shape.caller,h.parent,Option.any_some,List.tail_cons,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨ready,typed,x,hit⟩,called⟩,_⟩ := ok
  exact ⟨ready,typed,⟨x,decoded hit⟩,called⟩

theorem total (source : echo bs = some p) (ready : checks p = true) (h : Ran p req r) :
    ∃ x, Parsed p r x := by
  obtain ⟨_,_,⟨head,rest⟩,_⟩ := layout h ready
  obtain ⟨_,seen,_⟩ := Transcript.checked source
  obtain ⟨_,release,_,⟨model,eqs⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  obtain ⟨steps,always⟩ := release.program.evidence.limit.2 model eqs obs
  let b : Raw.Budget := ⟨steps,r.budget.depth⟩
  have law := always r.answer.memory.calls.input r.answer.memory.world b h.deep
    (Nat.le_refl steps) (10*steps+4) (Nat.le_refl _)
  obtain ⟨_,reader,c,u,idx,init,prep,all⟩ := law
  cases body : reader.body with
  | none => simp [Raw.beginAt,idx,body] at init
  | some code =>
    simp only [Raw.beginAt,idx,Option.bind_eq_bind,Option.bind_some,body,
      Option.pure_def,Option.some.injEq] at init
    subst c
    rw [prepared prep] at all
    specialize all r.answer.memory.tape
    dsimp only at all
    split at all
    · cases all.2
    · rename_i answer run
      let x : Second obs := ⟨head,reader,code,steps,10*steps+4,answer⟩
      exact ⟨x,rest,idx,body,run,all.2.2⟩

#print axioms decoded
#print axioms layout
#print axioms total
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
