import HostCellService
import HostEchoChild

/-! The scalar arguments and both handles come from the evaluated
    request. Both launch branches share a single scheduler and use
    the same allocation history and admitted host replies. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def materialize (p : Schema.Program) (source : Start) (a : HostSpawn.Request) :
    Option Start := do
  let some (.scalar (.num .i64 x)) := a.entry 0 | none
  let some (.scalar (.num .u64 y)) := a.entry 3 | none
  let some (.shared (.mutex m)) := a.entry 1 | none
  let some (.shared (.atomic n)) := a.entry 2 | none
  let [mu,atom] := a.copies | none
  guard ((a.residual a.dst).isNone && clearAfterArgs a.entry && a.tag == 14 && a.dst == 35 &&
    x == 1 && y == 0 && m == cells.mutexId && n == cells.counterId && HostSpawn.same mu cells.mu &&
    HostSpawn.same atom cells.atom)
  Child.spawn p root.budget source cells x y

def locateAt (p : Schema.Program) (o : Heap.Oracle) (q : Start) : Option (Start × Start) := do
  guard (launchCheck q && parentData q.data && parentClear q.aux && Post.room q)
  let (next,a) ← prepare p o q
  let child ← materialize p next a
  return (next,child)

def inspect (p : Schema.Program) : Option (Chain × Start × Start × Start × Start) := do
  let (s,header,q) ← Accept.verify p
  guard (starts p (s.success grant) && Goal.EchoStart.verify p)
  guard (Post.room q)
  let z ← checkPath p q
  guard (z.ctrl.live.fid == 10)
  let child ← Child.spawn p root.budget z cells 1 0
  return (s,header,q,z,child)

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {f : Func} {out : Goal.Out}

private theorem atLaunch (a : Arrived p s header launch o) : launchCheck launch = true := by
  have loopCheck : atLoop launch 10 57 = true := by
    obtain ⟨code,l,outer,stack,site⟩ := a.atCopy.stack
    simp [atLoop,a.atCopy.fid,a.atCopy.alone,a.atCopy.clear,a.atCopy.fresh,a.atCopy.ticks,
      a.atCopy.active,a.atCopy.bottom,a.atCopy.views,a.atCopy.back,stack,site]
  have polling : poll launch 1 = true := by
    have owner : ∀ v ∈ (store launch).locals, v.owners.isEmpty = true := by
      intro v mem
      obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
      rw [a.poll.owners i v slot]
      rfl
    simp only [poll,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,
      List.isEmpty_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨a.late.1,fun v mem => List.isEmpty_iff.mp (owner v mem)⟩,
      a.poll.tickets⟩,a.poll.limit⟩,a.poll.listener⟩,a.poll.parent⟩,a.poll.count⟩,
      a.poll.openSlot⟩,a.late.2⟩
  have copy : sharedCopy launch = true := by
    obtain ⟨_,_,_,_,stack,fetch,code⟩ := a.copy
    simp [sharedCopy,stack,fetch,code]
  simp only [launchCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨loopCheck,polling⟩,a.after⟩,a.accepted⟩,a.socket⟩,copy⟩,a.holes⟩

theorem Arrived.memory (a : Arrived p s header launch o) : parentData launch.data = true := by
  have free : vacant launch.data = true := by
    have mu := a.separate 12 (by rw [a.frame]; rfl)
    have atom := a.separate 17 (by rw [a.frame]; rfl)
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr mu,beq_iff_eq.mpr atom⟩
  have clear : [31,32,33,34,35].all
      (fun i => (store launch).locals[i]? == some Raw.Full.empty) = true := by
    apply List.all_eq_true.mpr
    intro i mem
    exact (Bool.and_eq_true_iff.mp (a.holes i mem)).1
  simp only [parentData,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a.cursor,a.atCopy.active⟩,a.atCopy.bottom⟩,a.atCopy.views⟩,
    a.atCopy.back⟩,a.poll.tickets⟩,a.after⟩,free⟩,a.poll.parent⟩,a.accepted⟩,a.socket⟩,
    fun i mem => beq_iff_eq.mp (List.all_eq_true.mp clear i mem)⟩

theorem Arrived.locate [Goal.Meaning] (a : Arrived p s header launch o)
    (check : EchoParent.Launch.inspect p = some (f,out))
    (space : Post.room launch = true) (path : checkPath p launch = some z)
    (newChild : Child.spawn p root.budget z cells 1 0 = some child) :
    locateAt p o launch = some (z,child) := by
  have made : materialize p z request54 = some child := newChild
  have clean : parentClear launch.aux = true := by rw [a.frame]; rfl
  simp [locateAt,atLaunch a,a.memory,clean,space,a.prepared check path,made,guard]

structure Scheduled (p : Schema.Program) (o : Heap.Oracle) (s : Chain)
    (header launch z child : Start) : Prop where
  approach : Arrived p s header launch o
  actual : locateAt p o launch = some (z,child)
  checked : Visits p root.budget launch EchoShared.launch z
  worker : Child.spawn p root.budget z cells 1 0 = some child
  control : z.ctrl.ticks = 62
  callerId : z.ctrl.live.fid = 10
  selected : ∀ yes, let r := resultPool (incoming s o launch) z child yes
    let j := if yes then some 2 else none
    Tasks.Reachable (combined p o (rest p (locateAt p o))) (.running s.firstPool) (.running r) ∧
    r.cells = (s.finished o).cells ∧
    r.tasks.read 1 = some (.live 10 (back z j)) ∧
    r.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
    r.tasks.next = (if yes then 3 else 2) ∧
    Separate (back z j) ∧ (back z j).data = launch.data ∧
    (back z j).aux 35 = some (HostSpawn.answer j) ∧
    ∀ i, i ≠ 35 → (back z j).aux i = fixed i

theorem Scheduled.memory (h : Scheduled p o s header launch z child) : parentData z.data = true := by
  obtain ⟨_,_,_,_,_,_,same,_⟩ := h.selected false
  have eq : z.data = launch.data := same
  exact eq.symm ▸ h.approach.memory

theorem scheduled [Goal.Meaning] (ok : inspect p = some (s,header,launch,z,child))
    (check : EchoParent.Launch.inspect p = some (f,out)) (one : o 0 = true) (two : o 1 = true) :
    Scheduled p o s header launch z child := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,Bool.and_eq_true] at ok
  obtain ⟨s,h,q,replay,_,⟨go,_⟩,_,space,_,path,_,parent,_,newChild,rfl,rfl,rfl,rfl,rfl⟩ := ok
  have a := reached replay o one two
  have done := a.locate check space path newChild
  have received := replay
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,a.joined,
    Option.some.injEq,Option.pure_def,Prod.mk.injEq] at received
  obtain ⟨_,rfl,_,trace,_,eq⟩ := received
  rw [eq] at trace
  obtain ⟨visit,cost,_⟩ := resumed path a.separate none
  refine ⟨a,done,visit,newChild,cost.trans (congrArg (· + 5) a.atCopy.ticks),beq_iff_eq.mp parent,fun yes => ?_⟩
  obtain ⟨hit,cells,first,second,number⟩ := a.scheduler trace go done yes
  obtain ⟨disjoint,_,data,dst,frame⟩ := a.caller path (if yes then some 2 else none)
  exact ⟨hit,cells,first,second,number,disjoint,data,dst,frame⟩

#print axioms scheduled
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
