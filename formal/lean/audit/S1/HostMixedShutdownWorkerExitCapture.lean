import HostMixedShutdownWorkerExitSite

/-! Read the two U64 counters from the actual memory. The handle is
    the mutex transferred at spawn. A worker at site 47 needs no search. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Exit
open EchoStart (cursor)
variable {ticks : Nat} {stop : Bool} {got sent : Int}

def requestAt (got sent : Int) : EchoLock.Request :=
  ⟨1,number got .U64,number sent .U64⟩

def ticket (w : Start) (x : Int) (body : EchoStart.Body) (t : Store)
    (ticks : Nat) (got sent : Int) : Continuous.Lock :=
  ⟨locked w x body t ticks,requestAt got sent,cursor w.ctrl.saved (ticks+1) (body.inside 17)⟩

theorem captured (ops : Code p body)
    (d : Child.Dispatch p g body z b duo x y q w) (words : Counts t got sent) (a : Span) :
    EchoLock.capture p ⟨EchoLock.kind,47,a⟩ (Buffer.handles (locked w x body t ticks)) =
      some (requestAt got sent) := by
  let frame := Buffer.handles (locked w x body t ticks)
  have handle : frame.mutex 1 = some 1 := by
    change (match w.aux 1 with
      | some (.shared (.mutex j)) => some j
      | _ => none) = some 1
    rw [d.held.2]
    rfl
  have read : ∀ i v, t.locals[i]? = some (number v .U64) →
      Raw.Full.load frame.store ⟨i,[]⟩ = some (number v .U64) := by
    intro i v slot
    change Raw.Full.load t _ = _
    simp [Raw.Full.load,Raw.Full.locate,resolve,Raw.Full.get,slot,guard]
  have left := read _ _ words.received
  have right := read _ _ words.posted
  have fit : (fits p false 64 (.Int .U64) (number got .U64) &&
      fits p false 64 (.Int .U64) (number sent .U64)) = true := by
    simp [number,fits,words.first,words.second]
  have site : EchoLock.site ⟨EchoLock.kind,47,a⟩ = true := rfl
  change EchoLock.capture p _ frame = _
  simp only [EchoLock.capture,ops.program,site,Bool.and_self,handle,guard,
    show 0 < 1 by decide,ite_true,pure,bind,Option.bind,left,right,fit]
  rfl

theorem atLock (ops : Code p body) (point : EchoStart.Worker p g body sp)
    (room : ticks+27 ≤ b.steps) :
    locate p b (locked w x body t ticks) = some (.lock 0) := by
  obtain ⟨a,atSite⟩ := ops.lock
  have fetch : Raw.machine.fetch ⟨body.loop.body,16⟩ =
      some (⟨EchoLock.kind,47,a⟩,⟨body.loop.body,17⟩) := by
    simp only [Raw.machine,Raw.advance,atSite,Option.map_some]
  have free : spent Raw.machine b (locked w x body t ticks).ctrl = false := by
    simp only [locked,WorkerTurn.install,cursor,EchoStart.Body.inside,spent,fetch,
      Option.isSome_some,Bool.true_and,decide_eq_false_iff_not]
    omega
  rw [locate,point.receive.worker]
  change find p g b (_+1) 0 _ _ = _
  rw [find,free]
  simp only [locked,WorkerTurn.install,cursor,EchoStart.Body.inside,Raw.Full.place,fetch]
  rfl

#print axioms captured
#print axioms atLock
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
