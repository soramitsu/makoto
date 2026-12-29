import HostCellEntryRouted
import TaskTermination

/-! Constructor and wrapper calls spend one source tick each. The
    current procedure sets the price of a tick. This allows a parent
    to reserve time for a child even if the child starts at tick zero. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

namespace Dispatch
namespace Rules

open HostReserve.VC (Input actual boot)

variable {input : HostReserve.VC.Input} {inv : Contract obs} {rest : Driver obs}
  {tags : WorkerTags}

variable {rates : Nat → Nat}

open Tasks.Bound (spends ranked finishes)

def price (b : Raw.Budget) (rates : Nat → Nat) (q : Node obs) : Nat :=
  (b.steps - q.ctrl.ticks) * (rates q.data.host.calls.live.fid + 1) + 1

theorem cheaper {v : Node obs} (room : q.ctrl.ticks < b.steps)
    (step : v.ctrl.ticks = q.ctrl.ticks + 1)
    (fid : v.data.host.calls.live.fid = q.data.host.calls.live.fid) :
    price b rates v < price b rates q := by
  have len : b.steps - q.ctrl.ticks = b.steps - (q.ctrl.ticks + 1) + 1 := by omega
  rw [price,price,step,fid,len,Nat.add_mul,Nat.one_mul]
  omega

theorem registerCost {d : Request} (ok : make p b q = some d) (j : Nat) :
    price b rates (registered p b q d j) < price b rates q := by
  obtain ⟨_,_,h,_⟩ := (prepared ok).source
  exact cheaper h.room h.tick rfl

theorem publishCost {x : Wrap} (ok : wrapper p b q = some x) :
    price b rates (result p b q x o) < price b rates q := by
  obtain ⟨_,_,_,_,h,_⟩ := (verified ok).call
  exact cheaper h.room h.tick rfl

#print axioms cheaper
#print axioms registerCost
#print axioms publishCost

end Rules

end Dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
