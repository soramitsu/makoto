import HostTaskReplyTurn

/-! One checked launch and the original call frame suffice for
    the refused-worker branch through the next header. The caller
    can use any admitted close reply and any word present at fire. -/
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
variable {y : Int} {d : Again.Increment} {lim : Raw.Budget}

theorem completed (hit : send p b worker q = some (u,c)) (ok : checked p = true)
    (read : source q = true) (free : EchoDetach.Free (frame q))
    (input : inspect p q = some (f,x)) (dest : slots f = true) (wide : 4 ≤ slice)
    (level minimum : Nat) (base : Mutex.Machine) (caller : Raw.Budget) (o : Heap.Oracle) :
    let driver := OptionStep.route p level minimum slice worker base .resuming
    let act := (Constructor.machine p caller o driver).dispatch
    let a := Mutex.Accept.back u none
    ∃ v : Start, ∃ d : Again.Increment, act a = .next v ∧
      Resumed p (time level minimum slice a) u none v ∧
      act v = .atomic 2 3 (EchoCounter.op .failed d.resume) ∧
      Requested p (time level minimum slice v) v x d ∧
      ∀ y, Raw.Data.inRange .U64 y = true →
        let w := d.resume 42 (EchoCounter.word y)
        ∃ t, act w = .next t ∧ Rejoined p (time level minimum slice w) d y t ∧
          t.ctrl.ticks = q.ctrl.ticks+13 ∧
          t.data.host.world.history.length = q.data.host.world.history.length+1 ∧
          t.data.host.tape = Machine.tail q.data.host.tape ∧
          t.data.next = q.data.next ∧ t.data.stock = q.data.stock ∧
          t.aux = setSlot q.aux 38 (some (.record 3 [])) := by
  intro driver act a
  obtain ⟨v,d,start,h,charge,r,ticks⟩ :=
    refused hit ok read free input wide level minimum base caller o
  have aux : v.aux = setSlot q.aux 38 (some (.record 3 [])) := by
    rw [h.slots,frame,(sent hit).frame]
    rfl
  have clear : v.aux 37 = none := by rw [aux];exact free.2.2.1
  have same := h.state.trans (sent hit).memory
  refine ⟨v,d,start,h,charge,r,?_⟩
  intro y bound w
  obtain ⟨t,next,last⟩ := rejoin (slice := slice) (prepared hit input h) r clear dest bound
    (by omega) level minimum worker caller base o
  refine ⟨t,next,last,by rw [last.ticks,ticks],?_,?_,?_,?_,?_⟩
  · rw [last.data,← same]
    exact r.effect
  · rw [last.data,← same]
    exact r.tail
  · rw [last.data,← same]
    exact r.path.closed.cursor
  · rw [last.data,← same]
    exact r.path.closed.stock
  · rw [last.slots,r.path.closed.same,aux]

#print axioms completed
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
