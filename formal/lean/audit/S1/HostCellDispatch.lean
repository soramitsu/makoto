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

private theorem accepted {c w : Start} (entered : Child.enter p root.budget c = some w) :
    EchoClosure.check p = true := by
  unfold Child.enter at entered
  split at entered <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at entered
  obtain ⟨_,_,ran⟩ := entered
  split at ran <;> try contradiction
  split at ran <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ran
  exact ran.choose_spec.1.2

theorem Scheduled.childCursor (h : Scheduled p o s header launch z child) :
    child.data.next = 2 := by
  have run := h.worker
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at run
  obtain ⟨_,_,_,_,_,_,eq⟩ := run
  rw [← eq]
  obtain ⟨_,_,_,_,_,_,same,_⟩ := h.selected false
  have mem : z.data = launch.data := same
  change z.data.next = 2
  rw [mem,h.approach.cursor]

theorem dispatchChild {g : Func} {body : Goal.EchoStart.Body} {w : Start}
    (d : Child.Dispatch p g body z root.budget cells 1 0 child w)
    (entered : Child.enter p root.budget child = some w) (cursor : child.data.next = 2) :
    (combined p o (rest p (locateAt p o))).dispatch child = .next w := by
  obtain ⟨h,args,u,v,slot,code,atStart,_⟩ := d.controls
  have call : workerCall child = true := by
    have checked := (Bool.and_eq_true_iff.mp (accepted entered)).1
    unfold Closure.accepts at checked
    rw [slot] at checked
    cases f7 : p.fns[7]? with
    | none => rw [f7] at checked; contradiction
    | some g =>
      rw [f7] at checked
      simp [code,EchoClosure.callBody] at checked
      simp [workerCall,atStart,Child.start,EchoClosure.caller,EchoClosure.callBody,checked.2]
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
  have free : clearAfterArgs (Child.rights cells.mu cells.atom) = true := by rfl
  have argsOk : (store child).locals = (Child.scalars 1 0).locals := by
    unfold store
    rw [d.caller]
  have relay : workerTurn p child = some w := by
    simp [workerTurn,call,cursor,argsOk,d.held.1,free,Child.rights,entered,d.space,guard]
    rfl
  simp [combined,d.held.1,Child.rights,skip,rest,cost,id,relay]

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
  rw [dispatchChild proof entered h.childCursor]
  exact .next

#print axioms Scheduled.runChild
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
