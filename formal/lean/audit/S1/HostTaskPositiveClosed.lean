import HostTaskPositiveReply

/-! One transition from the post-spawn loop header to the first
    completion poll. The counter, slots and rights survive listener close. -/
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

structure Closed (p : Schema.Program) (b : Raw.Budget) (q g : Start) (a : Limit) : Prop where
  on : active q = true
  loop : Listener.header q = true
  met : Met q a
  final : active g = true
  values : same g a = true
  poll : place Raw.machine g.ctrl.live.stack = 68
  time : g.ctrl.ticks = q.ctrl.ticks + 11
  status : (store g).locals[44]? = some (number (answerAt q a) .I64) ∧
    (store g).locals[45]? = some (number (answerAt q a) .I64)
  tape : g.data.host.tape = Machine.tail q.data.host.tape
  world : g.data.host.world =
    Host.charge (Worker.Joint.Listener.net a.fd).call.op q.data.host.world
  cursor : g.data.next = q.data.next
  stock : g.data.stock = q.data.stock
  rights : g.aux = q.aux
  path : ∃ f r t, p.fns[10]? = some f ∧
    runPathAt b p f exitSites q = some r ∧ r.ctrl.ticks = q.ctrl.ticks + 7 ∧
    Issued p f r a ∧ runPathAt b p f [65] r = some t ∧
    runPathAt b p f waitSites t = some g

theorem closed (ok : close p b q = some g) : ∃ a, Closed p b q g a := by
  simp only [close,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨on,loop⟩,a,limit,f,fn,r,pre,_,⟨ready,cut⟩,t,at65,_,post,_,⟨slots,time⟩,rfl⟩ := ok
  obtain ⟨before,left⟩ := walked pre
  obtain ⟨after,right⟩ := walked post
  have bound := met limit
  have sent := issuing fn bound.socket.2 ready
  obtain ⟨out,frame,_⟩ := sent.ran at65
  simp only [closedSlots,Bool.and_eq_true,beq_iff_eq] at slots
  obtain ⟨⟨⟨⟨last,same⟩,site⟩,result⟩,copy⟩ := slots
  refine ⟨a,on,loop,bound,last,same,site,time,⟨result,copy⟩,?_,?_,?_,?_,
    right.rights.trans (frame.trans left.rights),f,r,t,fn,before,cut,sent,at65,after⟩
  · rw [right.tape,out,← left.tape]; rfl
  · rw [right.world,out,← left.world]; rfl
  · rw [right.cursor,out,← left.cursor]; rfl
  · rw [right.stock,out,← left.stock]; rfl

theorem Closed.traced (h : Closed p b q g a) (frame : q.aux = fixed) (o : Heap.Oracle) :
    ∃ f r t, p.fns[10]? = some f ∧ RouteAt b p f o exitSites q r ∧
      Issued p f r a ∧ RouteAt b p f o [65] r t ∧ RouteAt b p f o waitSites t g ∧
      Separate g := by
  obtain ⟨f,r,t,fn,pre,_,sent,at65,post⟩ := h.path
  have before := tracedAt frame (separate frame (vacantOf h.on)) pre o
  have atCall := before.result.2.2.1.trans frame
  have call := tracedAt atCall before.result.2.1 at65 o
  have after := tracedAt (call.result.2.2.1.trans atCall) call.result.2.1 post o
  exact ⟨f,r,t,fn,before,sent,call,after,after.result.2.1⟩

#print axioms closed
#print axioms Closed.traced

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
