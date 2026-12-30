import HostMixedCounterFrame

/-! The generic constructor accepts the checked U64 literal.
    No move or allocator draw is needed to create the counter. -/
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

namespace Decision
open EchoParent (FailureSpans listenSite status)
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {x : Second obs} {s₀ : Store} {fd : Int} {i : Nat} {t : Schema.Ty}
    {v : Raw.Full.Value}
variable {q : Plan} {addr : Int} {cap : Nat}
variable {y : Trial obs}

namespace FirstWrap.Counter
open Offset.Alone
variable {j : Constructor.Request} {d₀ : Driver obs} {w : Schema.Func} {v₀ : Node obs}

theorem accepts (shape : Layout p r x q g w) (a : Node obs) :
    Constructor.accepts p a r.parent g instruction (EchoCounter.word 0) =
      some ⟨.atomic,3,EchoCounter.word 0⟩ := by
  obtain ⟨decl,idx,ghost,ty⟩ := shape.raw
  have free : (EchoCounter.word 0).owners = [] := by
    simp [EchoCounter.word,Raw.Full.Value.owners,Raw.Full.Kind.owns,number]
  have makes : EchoShared.maker .AtomicNew (.Int .U64) (.Atomic (.Int .U64)) g = true :=
    shape.makes
  simp [Constructor.accepts,instruction,shape.builtin,shape.empty,free,
    idx,ghost,ty,EchoShared.atomic,List.contains_iff_mem.mp shape.thread,shape.fits,guard,makes]

theorem construct (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3 < req.budget.steps) :
    let a := start p req r x q addr y j
    make p req.budget a = some (request a) := by
  let a := start p req r x q addr y j
  have data : Calls.shape p a.data.host.calls = true := (Constructor.prepared mk).shape
  have hole : CellStep.hole a 13 = true := (slots h mk which).2.1
  have attrs : caller p req.budget a instruction = some (r.parent,g) := by
    have idx : p.fns[a.ctrl.live.fid]? = some r.parent := h.first.shape.caller
    have deep : 0 < req.budget.depth := by rw [h.first.depth]; omega
    have good : a.ctrl.ticks < req.budget.steps := time
    simp only [caller,idx,instruction,shape.maker,Option.bind_eq_bind,Option.bind_some,
      good,decide_true,shape.plain,Option.isNone_none,h.first.shape.parent,data,hole]
    change (do
      guard (true && 0 < req.budget.depth && (10 : Nat) == 10 && true && (0 : Nat) == 0 &&
        !([] : List Nat).contains 13 && 0 ≤ 13 && true && true)
      return (r.parent,g) : Option (Schema.Func × Schema.Func)) = _
    simp [deep,guard]
  have zero : Raw.Full.constant (.Int "0" .U64) = some (EchoCounter.word 0) := by cbv
  have read : readOperand (store a) instruction.arg = some (EchoCounter.word 0,store a) := by
    simp [instruction,readOperand,zero]
  have kept : Calls.shape p (Machine.put a.data.host.calls (store a)) = true := data
  have pc : current a = some instruction := here shape
  change make p req.budget a = _
  simp only [make,pc,attrs,read,accepts shape a,kept,guard,ite_true,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  rfl

theorem advances (shape : Layout p r x q g w)
    (time : (position r x q y).ticks+2+3 < req.budget.steps) (j : Constructor.Request) :
    Constructor.next p req.budget (start p req r x q addr y j) =
      counterAt (code r x q) 14 ((position r x q y).ticks+2+3+1) := by
  obtain ⟨sp,pc⟩ := shape.zero
  let n := (position r x q y).ticks+2+3
  have free : ¬ n+1 > req.budget.steps := by unfold n;omega
  change (Raw.step Raw.machine p req.budget {} (counterAt (code r x q) 13 n)).state =
    counterAt (code r x q) 14 (n+1)
  simp only [counterAt,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,pc,
    Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,Bool.false_eq_true,
    ite_false,free,Raw.plan,Raw.invoke,shape.maker,shape.plain]
  rfl

#print axioms accepts
#print axioms construct
#print axioms advances
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
