import HostTaskReplyCharge

/-! Starting from the actual launch, dispatch the refused option and
    then run the close, save its status and publish a single increment.
    Its continuation reads the old counter word only when fired. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}

structure Requested (p : Schema.Program) (b : Raw.Budget) (v : Start) (x : Int)
    (d : Again.Increment) : Prop where
  check : denied p b v = some d
  path : Cycle.Charge p b v d
  next : Raw.Full.place Raw.machine d.after.live.stack = 64
  spent : d.after.ticks = v.ctrl.ticks+3
  data : d.here.data = saved v.data x
  effect : d.here.data.host.world.history.length = v.data.host.world.history.length+1
  tail : d.here.data.host.tape = Machine.tail v.data.host.tape
  shape : ∃ body l outer m, Tail body l outer m ∧ d = payment body l outer m v x

theorem requested {lim : Raw.Budget}
    (h : Resumed p lim u none v) (ready : Prepared p f v x) (wide : 3 ≤ slice)
    (level minimum : Nat) (worker caller : Raw.Budget) (base : Mutex.Machine) (o : Heap.Oracle) :
    let driver := OptionStep.route p level minimum slice worker base .resuming
    ∃ d : Again.Increment, (Constructor.machine p caller o driver).dispatch v =
      .atomic 2 3 (EchoCounter.op .failed d.resume) ∧
      Requested p (time level minimum slice v) v x d := by
  intro driver
  have paid : v.ctrl.ticks+3 ≤ (time level minimum slice v).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  obtain ⟨body,l,outer,m,shape,pos⟩ := h.cursor
  have here : v.ctrl = pending body l outer m (u.ctrl.ticks+4) := pos
  have ran := deny ready here h.refused.2 paid
  exact ⟨_,request h ran worker caller base o,ran,(charged ran).2.2.2.1,rfl,rfl,rfl,
    history v.data x,rfl,body,l,outer,m,shape,rfl⟩

theorem refused (hit : send p b worker q = some (u,c)) (ok : checked p = true)
    (read : source q = true) (free : EchoDetach.Free (frame q))
    (input : inspect p q = some (f,x)) (wide : 4 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let driver := OptionStep.route p level minimum slice worker base .resuming
    let dispatch := (Constructor.machine p caller o driver).dispatch
    let a := Mutex.Accept.back u none
    ∃ v : Start, ∃ d : Again.Increment, dispatch a = .next v ∧ Resumed p (time level minimum slice a) u none v ∧
      dispatch v = .atomic 2 3 (EchoCounter.op .failed d.resume) ∧
      Requested p (time level minimum slice v) v x d ∧ d.after.ticks = q.ctrl.ticks+12 := by
  intro driver dispatch a
  obtain ⟨v,start,h⟩ := scheduled hit ok read free wide none level minimum base caller o
  obtain ⟨d,act,r⟩ := requested (slice := slice) h (prepared hit input h) (by omega)
    level minimum worker caller base o
  exact ⟨v,d,start,h,act,r,by rw [r.spent,h.paid,(sent hit).elapsed]⟩

#print axioms requested
#print axioms refused
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
