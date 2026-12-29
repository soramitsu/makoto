import HostCellRelayWorker
import HostCellRelayEcho
import HostCellContinuousTable

/-! Link a delivered worker to every ordinary step that leads to a
    lock request. The callback keeps the interrupted activation.
    On publication the same worker retains its table and the ordinary
    store still has holes at the external slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full Raw.Full.Goal SharedCells Mutex.Accept
open Mutex (Start Table)
open Mutex.Accept.WorkerTurn (Config Mem)
open HostReserve.VC.Package.Echo.Parent
open EchoParent (Cells)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {b : Raw.Budget} {n i tag : Nat}
    {k : List (Raw.Frame Raw.Window)} {t : FixedSlots.Table Handle}
    {a u : Table} {w : Start} {d : Continuous.Lock} {c : Cells}

theorem Watching.afterLock {cur up : Config} {body : Raw.Block} {id : Nat}
    (watch : Watching p f id k t cur)
    (stack : up.saved = cur.saved) (same : up.live.fid = cur.live.fid)
    (step : Raw.step Raw.machine p b {} cur = ⟨.call,.running,EchoLock.child up body⟩)
    (ticks : Nat) : Watching p f id k t (EchoLock.Context.resume up ticks) := by
  cases watch with
  | here who tail scope =>
    have next := FixedSlots.advance (c := cur) scope b {}
    rw [step] at next
    simp only [FixedSlots.Preserved,EchoLock.child,List.head?_cons,Option.some.injEq] at next
    obtain ⟨_,_,fr,eq,active⟩ := next
    cases eq
    exact .here (same.trans who) (stack.trans tail) active
  | below pre fr saved who scope =>
    exact .below pre fr (stack.trans saved) who scope

structure Guarded (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window))
    (c : Cells) (w : Start) : Prop where
  lookup : p.fns[7]? = some f
  tracking : Watching p f 7 k (EchoClosure.handles c.mu c.atom) w.ctrl
  roots : FixedSlots.Supports (FixedSlots.roots f) (EchoClosure.handles c.mu c.atom)
  held : w.aux = Child.rights c.mu c.atom
  separate : Separate w

theorem delivered {body : EchoStart.Body} {sp : Span}
    {x y : Int} {origin worker : Start}
    (point : EchoStart.Worker p f body sp)
    (done : Child.Dispatch p f body origin b c x y worker w) :
    Guarded p f w.ctrl.saved c w := by
  obtain ⟨_,_,_,_,_,_,atF,_,_,_,ready,_⟩ := EchoClosure.forward
    (m := c.mu) (a := c.atom) point.closure rfl rfl x y
  cases Option.some.inj (point.receive.worker.symm.trans atF)
  have here : w.ctrl.live.fid = 7 := by
    obtain ⟨_,_,_,_,_,_,_,after,_⟩ := done.controls
    rw [after]
    rfl
  exact ⟨point.receive.worker,.here here rfl done.ext,ready,done.held.2,done.free.2⟩

theorem beforeLock (ready : Guarded p f k c w)
    (ok : Continuous.inspect p b n w = some d) :
    Guarded p f k c d.node ∧ d.request.id = c.mutexId := by
  have complete := Continuous.reached ok
  have ran : Continuous.run p f b n w.ctrl w.data.host =
      some (d.node.ctrl,d.node.data.host) := by
    simp only [Continuous.inspect,ready.lookup,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Prod.exists,Calls.guarded] at ok
    obtain ⟨_,_,ctrl,mem,checked,go⟩ := ok
    split at go <;> try contradiction
    simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at go
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := go
    exact checked
  have seen := along (i := 1) (h := c.mu) ready.lookup rfl ready.tracking ran
  have held := complete.held.trans ready.held
  obtain ⟨_,_,_,_,_,_,_,capture,_⟩ := complete.site
  have target := (EchoLock.captured capture).2.2.1
  have mutex : (Buffer.handles d.node).mutex 1 = some c.mutexId := by
    unfold Buffer.handles
    rw [held]
    rfl
  refine ⟨⟨ready.lookup,seen,ready.roots,held,?_⟩,Option.some.inj (target.symm.trans mutex)⟩
  intro i occupied
  have valid := (Continuous.traced ran).finish.current
  have bound := (Continuous.traced ran).post
  have indexed := valid.symm.trans complete.arrived
  change Calls.shape p d.node.data.host.calls = true at bound
  simp only [Calls.shape,Calls.State.acts,List.all_cons,indexed,ready.lookup,Bool.and_eq_true] at bound
  apply emptyAt bound.1
  apply (ready.roots i).mp
  rw [held] at occupied
  match i with
  | 0 | _+3 => contradiction
  | 1 | 2 => rfl

theorem afterLock {old new : EchoLock.V} {ticks : Nat}
    (ready : Guarded p f k c d.node) (reached : Continuous.Reached p b n w d)
    (done : Continuous.Update p b d old new ticks) :
    Guarded p f k c (Continuous.back d ticks) := by
  obtain ⟨_,_,_,_,_,_,_,_,parent⟩ := reached.site
  obtain ⟨_,_,_,_,charged,_⟩ := done.proof
  exact ⟨ready.lookup,ready.tracking.afterLock (by rw [parent]; rfl)
    (by rw [parent]; rfl) charged ticks,ready.roots,ready.held,ready.separate⟩

theorem locked (ready : Guarded p f k c w)
    (ran : Continuous.Applied p b n a u i tag w d) :
    d.request.id = c.mutexId ∧
    ∃ ticks, u.tasks.read i = some (.live tag (Continuous.back d ticks)) ∧
      Guarded p f k c (Continuous.back d ticks) := by
  obtain ⟨atLock,mu⟩ := beforeLock ready ran.checked
  obtain ⟨_,_,_,_,ticks,_,_,_,updated,_,current⟩ := ran.recorded
  exact ⟨mu,ticks,current,afterLock atLock ran.path updated⟩

#print axioms Watching.afterLock
#print axioms delivered
#print axioms beforeLock
#print axioms afterLock
#print axioms locked
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
