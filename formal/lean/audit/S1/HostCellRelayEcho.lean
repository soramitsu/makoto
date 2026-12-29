import HostCellRelayStep
import HostEchoChild

/-! The ordinary entry checker has no values of shared type.
    For a delivered Echo request, the general call check instead
    yields the exact pair of nodes used by the scheduler. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full Raw.Full.Goal EchoParent Closure
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def echo (c : Cells) (x y : Int) : List Slot :=
  [.signed x,.cell c.mu (.Refined 2),.cell c.atom (.Int .U64),.unsigned y]

def request (c : Cells) (x y : Int) := EchoSpawn.request (c.parent x y) (c.args x y)

variable {obs : Machine.Obs} {p : Schema.Program} {f g : Func} {x y : Int}
    {b : Raw.Budget} {c : Cells} {body : EchoStart.Body} {sp : Span}
    {source child worker : Node obs}

theorem echoReady (point : EchoStart.Worker p g body sp)
    (left : Raw.Data.inRange .I64 x = true) (right : Raw.Data.inRange .U64 y = true)
    (space : 0 < b.steps ∧ 1 < b.depth) (c : Cells) :
    admissible p (request c x y) captures.length 7 (echo c x y) b = true := by
  have validSlots : checked (echo c x y) = true := by
    change ((Raw.Data.inRange .I64 x && ((decide (0 < c.mutexId) && true) &&
      ((decide (0 < c.counterId) && true) && (Raw.Data.inRange .U64 y && true)))) &&
      decide ([c.mutexId,c.counterId].Nodup)) = true
    simp [left,right,c.legal.1,c.legal.2.1,c.legal.2.2]
  have sent : received (request c x y) captures.length (echo c x y) = true := by
    simp [received,request,captures,echo,EchoSpawn.request,Cells.args,EchoSpawn.Args.mu,
      EchoSpawn.Args.count,Cells.mu,Cells.atom,EchoShared.child,EchoShared.mutexHandle,
      EchoShared.counter,grants,HostSpawn.same,handle,SharedCells.wrapped,SharedCells.raw,
      List.zipIdx_cons,equalValue,S1.Value.num]
  have known := Bool.and_eq_true_iff.mp point.closure
  exact (Bool.and_eq_true_iff).mpr ⟨(Bool.and_eq_true_iff).mpr
    ⟨(Bool.and_eq_true_iff).mpr ⟨(Bool.and_eq_true_iff).mpr ⟨validSlots,sent⟩,known.1⟩,
      known.2⟩,decide_eq_true space⟩

theorem echoExact (point : EchoStart.Worker p g body sp)
    (space : 0 < b.steps ∧ 1 < b.depth)
    (made : Child.spawn p b source c x y = some child)
    (entered : Child.enter p b child = some worker)
    (done : Child.Dispatch p g body source b c x y child worker) :
    run p (request c x y) captures.length 7 (echo c x y) b source = some (child,worker) := by
  have ready := echoReady point done.ranges.1 done.ranges.2 space c
  have same : holds (echo c x y) = Child.rights c.mu c.atom := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  obtain ⟨h,args,u,v,_,_,start,after,send,_⟩ := done.controls
  have init : Child.root b source c x y child.ctrl = child := by
    rw [Child.spawn,done.boot] at made
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at made
    obtain ⟨_,_,_,rfl,_,_,same⟩ := made
    exact same
  have fit : Calls.shape p
      (Child.called child worker.ctrl x y c.mutexId c.counterId).data.host.calls = true := by
    have valid := done.typed.2
    simp only [Calls.shape,Calls.State.acts,done.suspended,done.service] at valid
    exact valid
  have next : Child.called child worker.ctrl x y c.mutexId c.counterId = worker := by
    have ctrl := done.ran
    rw [start,after] at ctrl
    have init' := init
    rw [start] at init'
    rw [after] at fit
    have call := Child.enterRoot (source := source) ctrl space.2 point.closure send
      (by rw [init']; exact fit)
    rw [init',entered] at call
    rw [after]
    exact Option.some.inj call.symm
  have use : initial source b 14 (echo c x y) child.ctrl = child := by
    unfold initial
    rw [same]
    exact init
  have afterCall : forward child 7 g.locals.length (echo c x y) worker.ctrl = worker := by
    unfold forward
    rw [point.width,same]
    exact next
  unfold run
  rw [ready,point.receive.worker]
  change (do
    let start ← Raw.beginAt Raw.machine p 14
    let ⟨.call,.running,t⟩ := Raw.step Raw.machine p b {} start | none
    let child' := initial source b 14 (echo c x y) start
    some (child',forward child' 7 g.locals.length (echo c x y) t)) = _
  rw [done.boot]
  simp only [Option.bind_eq_bind,Option.bind_some,done.ran,use,afterCall]

theorem echoDispatch [Meaning] {out : Out}
    (sent : Launch.Delivered p f out c x y) (point : EchoStart.Worker p g body sp)
    (source : Node obs) (space : 0 < b.steps ∧ 1 < b.depth) :
    ∃ child worker,
      dispatch p f 4 (Launch.versions f) (Launch.input f) (c.cloned x y) 35 14 captures 7
        (echo c x y) b source = some (child,worker) ∧
      Result p (c.cloned x y) (request c x y) 7 (echo c x y) b source child worker ∧
      Child.Dispatch p g body source b c x y child worker := by
  obtain ⟨child,worker,made,entered,done⟩ := Child.handoff sent point source b space.1 space.2
  have actual := echoExact point space made entered done
  have accepted : dispatch p f 4 (Launch.versions f) (Launch.input f) (c.cloned x y) 35 14
      captures 7 (echo c x y) b source = some (child,worker) := by
    rw [dispatch,sent.issued]
    exact actual
  obtain ⟨a,item,issued,pass⟩ := fromCheck accepted
  rw [sent.issued] at issued
  cases Option.some.inj issued
  exact ⟨child,worker,accepted,pass,done⟩

#print axioms echoReady
#print axioms echoExact
#print axioms echoDispatch
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
