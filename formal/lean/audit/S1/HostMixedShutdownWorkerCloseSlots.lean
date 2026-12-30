import HostMixedShutdownWorkerCloseEvaluate

/-! The worker's ordinary writes, including buffer range checks, keep
    the call arguments and the future close and atomic slots intact. -/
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


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}


structure Reserved (x y : Int) (s : Store) : Prop where
  socket : s.locals[0]? = some (number x .I64)
  parent : s.locals[3]? = some (EchoCounter.word y)
  capacity : 37 < s.locals.length
  open33 : s.locals[33]? = some Raw.Full.empty
  open35 : s.locals[35]? = some Raw.Full.empty
  tickets : HostLive.clear s 33 none = true

open EchoReceive (put putOther)

theorem Reserved.write {i : Nat} (h : Reserved x y t)
    (slot : 4 ≤ i ∧ i ≤ 32) (v : Raw.Full.Value) :
    Reserved x y (put t i v) := by
  refine ⟨(putOther (by omega : i ≠ 0)).trans h.socket,
    (putOther (by omega : i ≠ 3)).trans h.parent,by simpa [put] using h.capacity,
    (putOther (by omega : i ≠ 33)).trans h.open33,
    (putOther (by omega : i ≠ 35)).trans h.open35,?_⟩
  exact List.all_eq_true.mpr fun j mem =>
    List.all_eq_true.mp h.tickets j (List.mem_filter.mp mem).1

theorem Reserved.range (h : Reserved x y t) (u : Nat) :
    Reserved x y (EchoFrameCall.measured t u) := by
  have ok := (h.write (i := 20) (by decide) (number 0 .Usize)).write
    (i := 21) (by decide) (number u .Usize)
  refine ⟨ok.socket,ok.parent,ok.capacity,ok.open33,ok.open35,?_⟩
  exact ok.tickets

theorem Reserved.live (h : Reserved x y t) (signed : Raw.Data.inRange .I64 x = true)
    (owners : EchoClose.Free t) : EchoClose.Live t x y := by
  refine ⟨h.socket,signed,h.parent,?_,h.tickets,h.capacity,owners⟩
  rw [HostLive.available,h.open33]

theorem Reserved.receive (h : Reserved x y t) (out : Host.State) :
    Reserved x y (HostLive.write t 11 (some 4) out) := by
  refine ⟨?_,?_,?_,?_,?_,h.tickets⟩
  · simpa [HostLive.write] using h.socket
  · simpa [HostLive.write] using h.parent
  · simpa [HostLive.write] using h.capacity
  · simpa [HostLive.write] using h.open33
  simpa [HostLive.write] using h.open35
private theorem fresh (w : Start) (x y : Int) : Reserved x y (raw w x y) := by
  have before : Reserved x y (sized x y) := by
    unfold sized EchoReceive.space testedInput EchoStart.tested EchoStart.counted
      EchoStart.bumped EchoStart.guarded EchoStart.initialized EchoStart.used EchoStart.allocated
    repeat' apply Reserved.write _ (by decide)
    exact ⟨rfl,rfl,by change 37 < 38; decide,rfl,rfl,rfl⟩
  exact before.receive _

theorem opening (w : Start) (x y : Int) : Reserved x y (EchoHandoff.initial (got w x y)) := by
  unfold EchoHandoff.initial got filled sum amount flag copy
  repeat' apply Reserved.write _ (by decide)
  exact fresh w x y

#print axioms Reserved.write
#print axioms Reserved.range
#print axioms Reserved.live
#print axioms Reserved.receive
#print axioms opening
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
