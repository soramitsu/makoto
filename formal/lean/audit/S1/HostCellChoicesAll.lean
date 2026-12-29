import HostCellChoicesRows

/-! For the inspected Echo fork, characterize every task selection
    until the parent reaches its actual limit or a live worker invokes
    the service. No assumption about the service's behavior is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {r : Table}
  {header launch z child w : Start} {f : Func} {out : Goal.Out} {service : Service}
  {deny accept finalN finalY : Post.Config} {t : State}

def held (z : Start) (yes : Bool) (stop : Post.Config) : Start :=
  Post.suspended z (Post.selected yes) stop

/-- The two continuations after the child has already entered use
    the worker action supplied by the caller. Scheduling the parent
    twice has an explicit fault even if a worker would be runnable. -/
structure Exhaustive (m : Mutex.Machine) (r : Table) (z child w : Start)
    (deny accept : Post.Config) (service : Service) : Prop where
  start : Row m r (.spawn 14 child (back z)) none
  refused : Row m (resultPool r z child false) (.next (held z false deny)) none
  closed : Row m ((resultPool r z child false).resume 1 10 (held z false deny))
    (.fault .limit) none
  granted : Row m (resultPool r z child true) (.next (held z true accept)) (some (.next w))
  parentFirst : Row m ((resultPool r z child true).resume 1 10 (held z true accept))
    (.fault .limit) (some (.next w))
  childFirst : Row m ((resultPool r z child true).resume 2 14 w)
    (.next (held z true accept)) (some (service w))
  together : Row m (((resultPool r z child true).resume 1 10 (held z true accept)).resume 2 14 w)
    (.fault .limit) (some (service w))

private theorem incomingRun [Goal.Meaning]
    (input : Accept.inspect p = some (s,header,launch,z,child))
    (h : Scheduled p o s header launch z child) :
    Tasks.Reachable (legacy p o) (.running s.firstPool) (.running (incoming s o launch)) := by
  simp only [Accept.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at input
  obtain ⟨s,_,_,replay,_,⟨go,_⟩,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := input
  have a := h.approach
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,a.joined,
    Option.some.injEq,Option.pure_def,Prod.mk.injEq] at replay
  obtain ⟨_,rfl,_,trace,_,eq⟩ := replay
  rw [eq] at trace
  have ready := Mutex.joined a.joined
  have before := ready.run o (rest p (locateAt p o))
  simp only [terminal,a.one,a.two,Bool.true_and,if_true] at before
  refine .step before (.schedule (contents s o ready).1 ?_)
  unfold legacy
  rw [a.ordinary trace go]
  exact .next

private theorem started (h : Scheduled p o s header launch z child) :
    (machine p o service).dispatch launch = .spawn 14 child (back z) := by
  have act : (legacy p o).dispatch launch = .spawn 14 child (back z) := by
    unfold legacy
    rw [h.approach.delegate]
    simp [rest,h.approach.atCopy.ticks,h.approach.atCopy.fid,dispatch,h.actual]
  simp [machine,act,route]

private theorem converted {yes : Bool}
    (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (accept,finalY)) :
    (machine p o service).dispatch (back z (Post.selected yes)) = .next (held z yes accept) ∧
    (machine p o service).dispatch (held z yes accept) = .fault .limit := by
  have post := (Post.fromSpawn h yes ok).1
  have act : (legacy p o).dispatch (back z (Post.selected yes)) = .next (held z yes accept) :=
    post.dispatch h.callerId h.memory
  exact ⟨by simp [machine,act,route],cutoff (z := z) post.path⟩

theorem exhaustive [Goal.Meaning]
    (input : Accept.inspect p = some (s,header,launch,z,child))
    (check : EchoParent.Launch.inspect p = some (f,out)) (one : o 0 = true) (two : o 1 = true)
    (no : Post.validate p z (Post.selected false) = some (deny,finalN))
    (yes : Post.validate p z (Post.selected true) = some (accept,finalY))
    (service : Service) :
    Tasks.Reachable (machine p o service) (.running s.firstPool) (.running (incoming s o launch)) ∧
    ∃ g body sp w, Goal.EchoStart.Worker p g body sp ∧
      Child.Dispatch p g body z root.budget cells 1 0 child w ∧
      Exhaustive (machine p o service) (incoming s o launch) z child w deny accept service := by
  have h := scheduled input check one two
  refine ⟨prefixRun (incomingRun input h),?_⟩
  have verified : Goal.EchoStart.verify p = true := by
    simp only [Accept.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at input
    obtain ⟨_,_,_,_,_,⟨_,v⟩,_⟩ := input
    exact v
  obtain ⟨g,body,sp,point⟩ := Goal.EchoStart.verified verified
  obtain ⟨_,w,made,call,proof⟩ := Child.handoff (h.approach.links check).2.2
    point z root.budget (by decide) (by decide)
  cases Option.some.inj (made.symm.trans h.worker)
  refine ⟨g,body,sp,w,point,proof,?_⟩
  have old : (legacy p o).dispatch child = .next w := dispatchChild proof call h.childCursor
  have childStep : (machine p o service).dispatch child = .next w := by simp [machine,old,route]
  have handoff : (machine p o service).dispatch w = service w := forward proof
  have solo : Solo (incoming s o launch) launch := incomingOnly
  have pair := solo.fork rfl z child
  have alone := solo.resume (back z none)
  obtain ⟨dn,stopN⟩ := converted (service := service) h no
  obtain ⟨up,stopY⟩ := converted (service := service) h yes
  exact ⟨solo.row (started h),alone.row dn,(alone.resume _).row stopN,
    pair.row up childStep,(pair.left _).row stopY childStep,(pair.right _).row up handoff,
    ((pair.left _).right _).row stopY handoff⟩

#print axioms exhaustive
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
