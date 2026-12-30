import HostMixedCounterTable

/-! Record both registry rows and the exact state left at the second
    option. The counter wrapper uses the bit after the mutex bit even
    when it refuses. No ordinary allocation stock is spent. -/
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

theorem registeredAt (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3 < req.budget.steps) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := between p req a (before p req r x q addr y j)
    let u := registered p req.budget a (request a) 2
    t.tasks.read 1 = some (.live 10 u) ∧
      t.cells.read 1 = some j.cell ∧ t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
      t.cells.next = 3 ∧ u.aux 12 = some (.shared (.mutex 1)) ∧ u.aux 13 = some (.atomic 2) ∧
      u.data.next = req.next+1 ∧ u.data.stock = (node req r x q addr y).data.stock := by
  obtain ⟨_,_,idx,old⟩ := base mk (by omega) d
  have step := issued h shape mk which time d
  have same := step.other 1 (by rw [idx];decide)
  have live := step.current
  have cell := step.lookup
  have fresh := step.fresh
  rw [idx] at live cell fresh
  exact ⟨live,same.trans old,cell,fresh,rfl,rfl,rfl,rfl⟩

theorem completed (h : Context p req r x q addr cap) (shape : Layout p r x q g w)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (which : j.atSite = Decision.instruction)
    (time : (position r x q y).ticks+2+3+1 < req.budget.steps) (d : Driver obs) :
    let a := start p req r x q addr y j
    let t := finish p req a (before p req r x q addr y j)
    let u := output p req a
    t.tasks.read 1 = some (.live 10 u) ∧
      t.cells.read 1 = some j.cell ∧ t.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
      t.cells.next = 3 ∧ Separate u ∧ u.aux 12 = some (.shared (.mutex 1)) ∧
      u.aux 13 = none ∧ u.aux 14 = some (.optional
        (if req.oracle (req.next+1) then some (.shared (.atomic 2)) else none)) ∧
      u.data.next = req.next+2 ∧ u.data.stock = (node req r x q addr y).data.stock ∧
      u.ctrl = counterAt (code r x q) 15 ((position r x q y).ticks+2+3+2) := by
  have idx := (base mk (by omega) d).2.2.1
  have done := pair h shape mk which time d
  obtain ⟨_,one,two,next,_⟩ := registeredAt h shape mk which (by omega) d
  have live := done.active
  have sep := done.separate
  have move := done.move
  have ans := done.reply
  rw [idx] at live sep move ans
  exact ⟨live,one,two,next,sep,rfl,move,ans,rfl,rfl,positionAfter shape time j⟩

#print axioms registeredAt
#print axioms completed
end FirstWrap.Counter
end Decision
end Limit
end Reader
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
