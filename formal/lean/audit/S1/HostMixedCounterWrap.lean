import HostMixedCounterMake

/-! Recover the actual wrapper at offset fourteen. It reads the raw
    handle for cell two and uses the next allocator answer. Neither
    possible option has been consumed at offset fifteen. -/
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

def output (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs) :=
  Constructor.result p req.budget (registered p req.budget a (request a) 2)
    Constructor.Echo.word req.oracle

theorem call (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (paid : (position r x q y).ticks+2+3+1 < req.budget.steps) :
    let a := start p req r x q addr y j
    caller p req.budget (registered p req.budget a (request a) 2)
      Constructor.Echo.word.site = some (r.parent,w) := by
  let a := start p req r x q addr y j
  let u := registered p req.budget a (request a) 2
  have free : CellStep.hole u 14 = true := (slots h mk which).2.2.1
  have fit : Calls.shape p u.data.host.calls = true := (Constructor.prepared mk).shape
  have ctrl : u.ctrl = counterAt (code r x q) 14 ((position r x q y).ticks+2+3+1) :=
    advances shape (by omega) j
  have deep : 0 < req.budget.depth := by rw [h.first.depth];omega
  change caller p req.budget u Constructor.Echo.word.site = _
  simp only [caller,ctrl,counterAt,Constructor.Echo.word,h.first.shape.caller,shape.packer,
    Option.bind_eq_bind,Option.bind_some,paid,decide_true,shape.bare,Option.isNone_none,
    h.first.shape.parent,fit,free]
  change (do
    guard (true && 0 < req.budget.depth && (10 : Nat) == 10 && true && (0 : Nat) == 0 &&
      !([] : List Nat).contains 14 && 0 ≤ 14 && true && true)
    return (r.parent,w) : Option (Schema.Func × Schema.Func)) = _
  simp [deep,guard]

theorem packed (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (paid : (position r x q y).ticks+2+3+1 < req.budget.steps) :
    let a := start p req r x q addr y j
    wrapper p req.budget (registered p req.budget a (request a) 2) =
      some Constructor.Echo.word := by
  let a := start p req r x q addr y j
  let u := registered p req.budget a (request a) 2
  obtain ⟨sp,pc⟩ := shape.take
  have top : current u = some Constructor.Echo.word.site := by
    have ctrl : u.ctrl = counterAt (code r x q) 14 ((position r x q y).ticks+2+3+1) :=
      advances shape (by omega) j
    simp only [current,ctrl,counterAt,Raw.machine,Raw.advance,pc]
    rfl
  have fn : caller p req.budget u Constructor.Echo.word.site = some (r.parent,w) :=
    call h shape mk which paid
  obtain ⟨decl,slot,plain,ty⟩ := shape.raw
  have handleAt : u.aux 13 = some (.atomic 2) := rfl
  have blank : (store u).locals[13]? = some empty := clear h mk 13 (by decide) (by decide)
  have unused : u.data.host.calls.live.views.contains 13 = false := rfl
  change wrapper p req.budget u = _
  simp only [wrapper,top,fn,Option.bind_eq_bind,Option.bind_some]
  simp only [Constructor.Echo.word,slot,handleAt,ty,handle,Option.bind_some,plain,unused,
    shape.alloc,blank,shape.option,shape.wraps,guard]
  rfl

theorem positionAfter (shape : Layout p r x q g w)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps) (j : Constructor.Request) :
    (output p req (start p req r x q addr y j)).ctrl =
      counterAt (code r x q) 15 ((position r x q y).ticks+2+3+2) := by
  obtain ⟨sp,pc⟩ := shape.take
  let n := (position r x q y).ticks+2+3+1
  have free : ¬ (position r x q y).ticks+2+3+1+1 > req.budget.steps := by omega
  let a := start p req r x q addr y j
  change (Raw.step Raw.machine p req.budget {} (Constructor.next p req.budget a)).state =
    counterAt (code r x q) 15 (n+1)
  rw [advances shape (by omega)]
  simp only [counterAt,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,pc,
    Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,Bool.false_eq_true,
    ite_false,free,Raw.plan,Raw.invoke,shape.packer,shape.bare]
  rfl

#print axioms call
#print axioms packed
#print axioms positionAfter
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
