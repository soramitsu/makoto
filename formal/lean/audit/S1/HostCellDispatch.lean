import HostCellReturnLink

/-! Select the newly allocated child on the very same scheduler that
    ran setup, accepted the socket and returned the join handle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {f : Func} {out : Goal.Out}

theorem dispatchChild {g : Func} {body : Goal.EchoStart.Body} {w : Start}
    (d : Child.Dispatch p g body z root.budget cells 1 0 child w)
    (entered : Child.enter p root.budget child = some w) :
    (combined p o (rest p (locateAt p o))).dispatch child = .next w := by
  obtain ⟨_,_,_,_,_,_,atStart,_⟩ := d.controls
  have hole8 : hole child 8 = false := by
    unfold hole store
    rw [d.caller]
    rfl
  have empty : Mutex.make p root.budget child = none := by
    simp [Mutex.make,hole8,Calls.guarded]
  have skip : Mutex.dispatch p root.budget o child = none := by
    simp [Mutex.dispatch,empty,Mutex.wrap,d.held.1,Child.rights]
  have id : child.ctrl.live.fid = 14 := by rw [atStart]; rfl
  have cost : child.ctrl.ticks = 0 := by rw [atStart]; rfl
  simp [combined,d.held.1,Child.rights,skip,rest,cost,id,entered]

theorem Scheduled.runChild [Goal.Meaning] (h : Scheduled p o s header launch z child)
    (check : EchoParent.Launch.inspect p = some (f,out))
    (verified : Goal.EchoStart.verify p = true) :
    let r := resultPool (incoming s o launch) z child true
    ∃ g body sp w, Goal.EchoStart.Worker p g body sp ∧
      Child.Dispatch p g body z root.budget cells 1 0 child w ∧
      Tasks.Reachable (combined p o (rest p (locateAt p o))) (.running s.firstPool)
        (.running (r.resume 2 14 w)) ∧
      (r.resume 2 14 w).cells = (s.finished o).cells ∧
      (r.resume 2 14 w).tasks.read 1 = some (.live 10 (back z (some 2))) ∧
      (r.resume 2 14 w).tasks.read 2 = some (.live 14 w) := by
  intro r
  obtain ⟨g,body,sp,point⟩ := Goal.EchoStart.verified verified
  obtain ⟨u,w,made,entered,proof⟩ := Child.handoff (h.approach.links check).2.2
    point z root.budget (by decide) (by decide)
  cases Option.some.inj (made.symm.trans h.worker)
  obtain ⟨reached,same,parent,live,_⟩ := h.selected true
  refine ⟨g,body,sp,w,point,proof,.step reached ?_,same,parent,rfl⟩
  have read : r.tasks.read 2 = some (.live 14 child) := live
  refine .schedule read ?_
  rw [dispatchChild proof entered]
  exact .next

#print axioms Scheduled.runChild
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
