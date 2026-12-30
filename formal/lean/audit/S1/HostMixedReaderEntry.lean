import HostMixedReaderClock

/-! Echo's verified configuration reader terminates at child depth
    two for every environment payload. Use its real result and consumed
    tape to reduce each sufficiently deep parent check to the continuation
    after the first call. The parent's fuel and step limit remain free. -/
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

variable {bs : List UInt8} {req : HostBox.Request obs}

def checks (p : Schema.Program) :=
  plain p && Startup.check p && p.fns[10]?.any (fun fn => destination fn && continued fn)

structure Sample (obs : Machine.Obs) where
  parent : Schema.Func
  reader : Schema.Func
  frame : Store
  site : Nat
  span : Span
  rest : Raw.Block
  code : Raw.Block
  budget : Raw.Budget
  fuel : Nat
  answer : Machine.Nest.AnswerOf Raw.Window obs

structure Ran (p : Schema.Program) (req : HostBox.Request obs) (r : Sample obs) : Prop where
  shape : Shape p r.parent r.reader r.frame
  parent : r.parent.body = some (⟨launch,r.site,r.span⟩ :: r.rest)
  child : r.reader.body = some r.code
  depth : req.budget.depth = r.budget.depth+1
  deep : 2 ≤ r.budget.depth
  run : drive Raw.machine (Machine.engine obs) p r.reader r.budget r.fuel
    ⟨Raw.start Raw.machine 8 r.code,[],0⟩ (initial req r.reader r.budget) = .success r.answer
  word : IntegerEntry.integer .U16 r.answer.value

theorem total (source : echo bs = some p) (ready : checks p = true)
    (deep : 3 ≤ req.budget.depth) : ∃ r, Ran p req r := by
  obtain ⟨_,seen,main⟩ := Transcript.checked source
  obtain ⟨_,release,_,⟨model,eqs⟩,_⟩ := HostReserve.VC.Package.Echo.inspected seen
  have port := release.program.evidence.listen.2
  obtain ⟨steps,always⟩ := port model eqs obs
  let b : Raw.Budget := ⟨steps,req.budget.depth-1⟩
  have high : 2 ≤ b.depth := by change 2 ≤ req.budget.depth-1; omega
  have law := always req.input req.world b high (Nat.le_refl steps)
    (10*steps+4) (Nat.le_refl _)
  obtain ⟨_,reader,c,u,idx,start,prep,all⟩ := law
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1).2
  obtain ⟨f,slot,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ready).2
  obtain ⟨g,t,h⟩ := Startup.inspected valid slot
  cases Option.some.inj (idx.symm.trans h.callee)
  obtain ⟨i,span,rest,body⟩ := h.initial
  obtain ⟨st,tail,code⟩ := h.target
  simp only [Raw.beginAt,idx,Option.bind_eq_bind,Option.bind_some,code,
    Option.pure_def,Option.some.injEq] at start
  subst c
  rw [prepared prep] at all
  specialize all req.tape
  dsimp only at all
  split at all
  · cases all.2
  · rename_i answer ran
    let r : Sample obs := ⟨f,reader,t,i,span,rest,st::tail,b,10*steps+4,answer⟩
    have depth : req.budget.depth = b.depth+1 := by
      change req.budget.depth = req.budget.depth-1+1
      omega
    exact ⟨r,h,body,code,depth,high,ran,all.2.2⟩

def remaining (p : Schema.Program) (req : HostBox.Request obs) (d : Driver obs)
    (r : Sample obs) : Prop :=
  let ctrl := Raw.Nesting.resume (saved r.site r.span r.rest) r.answer.state.ticks
  let cost := r.answer.choices.length+1
  cost < req.fuel → ctrl.ticks < req.budget.steps →
    Runtime p req d (Dispatch.eval p r.parent req.budget req.oracle (req.fuel-cost)
      ctrl (resumed req r.parent r.frame r.answer))

theorem continuation {r : Sample obs} (dec : Raw.decodeAll bs = some p)
    (ready : checks p = true) (id : req.fid = 10) (args : req.args = [])
    (h : Ran p req r) (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔ remaining p req d r := by
  simp only [checks,Bool.and_eq_true,h.shape.caller,Option.any_some] at ready
  have path := called ready.1.1 h.shape ready.2.1 id h.depth h.deep h.child
    h.run h.word r.site r.span r.rest
  have live : req.budget.depth ≠ 0 := by rw [h.depth];omega
  have slot : p.fns[req.fid]? = some r.parent := id.symm ▸ h.shape.caller
  have start : Raw.beginAt Raw.machine p req.fid =
      some (cursor r.site r.span r.rest) := by
    simp [Raw.beginAt,id,h.shape.caller,h.parent,cursor]
  have prepared : Calls.prepare p r.parent req.args = some r.frame := args.symm ▸ h.shape.ready
  simp only [Dispatch.read,EchoLock.decodeExact,dec,Dispatch.start,live,if_false,slot,start,prepared]
  exact resume path h.depth (waitingStmt h.parent ready.2.2)

theorem entry (source : echo bs = some p) (ready : checks p = true)
    (id : req.fid = 10) (args : req.args = []) (deep : 3 ≤ req.budget.depth) (d : Driver obs) :
    Runtime p req d (Dispatch.read bs req) ↔ ∀ r, Ran p req r → remaining p req d r := by
  have dec := (Transcript.checked source).1
  constructor
  · exact fun safe _ ran => (continuation dec ready id args ran d).mp safe
  intro later
  obtain ⟨r,ran⟩ := total source ready deep
  exact (continuation dec ready id args ran d).mpr (later r ran)

#print axioms total
#print axioms continuation
#print axioms entry
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
