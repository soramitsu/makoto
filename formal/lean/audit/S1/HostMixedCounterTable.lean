import HostMixedCounterWrap

/-! The incoming table is the actual one after the mutex wrapper
    and successful switch. It has one runnable parent, the mutex
    at cell one, and next fresh identifier two. -/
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

def between (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs) (t : Pool obs) :=
  update p req.budget a (request a) t 1 10

def finish (p : Schema.Program) (req : HostBox.Request obs) (a : Node obs) (t : Pool obs) :=
  Constructor.second p req.budget a (request a) t 1 10 Constructor.Echo.word req.oracle

theorem base (mk : make p req.budget (node req r x q addr y) = some j)
    (paid : (position r x q y).ticks+1 < req.budget.steps) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    Only t a ∧ Registry p t ∧ t.cells.next = 2 ∧ t.cells.read 1 = some j.cell := by
  let v := node req r x q addr y
  have valid : Registry p (freshTable v) := Tasks.Table.valid_empty _
  have issued := Constructor.issued (alone v).1 valid (by simp [Separate,v,node]) mk d
  unfold before
  rw [FirstWrap.resume,if_pos (show v.ctrl.ticks+1 < req.budget.steps from paid)]
  dsimp only
  exact ⟨(((alone v).resume (registered p req.budget v j 1)).resume
    (publishedAt p req v j)).resume _,issued.valid,rfl,issued.lookup⟩

theorem issued (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3 < req.budget.steps) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    Issued p req.budget (machine p req.budget req.oracle d) t 1 10 a (request a)
      (between p req a t) := by
  obtain ⟨only,valid,_⟩ := base mk (by omega) d
  have ctor := construct h shape mk which time
  exact Constructor.issued only.1 valid (slots h mk which).1 ctor
    (Constructor.fallback p req.budget req.oracle d)

theorem pair (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := before p req r x q addr y j
    Constructor.Pair p req.budget (machine p req.budget req.oracle d)
      t 1 10 a (request a) Constructor.Echo.word req.oracle := by
  obtain ⟨only,valid,idx,_⟩ := base mk (by omega) d
  have ctor := construct h shape mk which (by omega)
  exact paired only.1 valid (slots h mk which).1 ctor (by rw [idx];exact packed h shape mk which time)
    rfl req.oracle d

#print axioms base
#print axioms issued
#print axioms pair
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
