import HostCellFiniteFork
import HostCellReturnLink

/-! Convert the actual spawn result and spend its grant at the detach
    call. Keep the finite parent's original clock across both switches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

def childId : Post.Task := some 2

def turn (p : Schema.Program) (x : Start) : Option (Post.Config × Start) := do
  guard (EchoDetach.check p && Post.room x)
  let stop ← Post.walk p budget childId (Post.before childId) x.ctrl
  let mid ← Post.firstFrame (Post.working x childId)
  guard (stop.ticks == 112 && Post.here stop.live.stack == some 59)
  let c ← Post.walk p budget childId (Post.later childId) stop
  let (id,out) ← Post.secondFrame mid
  guard (id == childId && out.grants.workers.isEmpty &&
    c.ticks == 114 && Post.finished childId c)
  return (stop,⟨c,x.data,out.slots⟩)

variable {p : Schema.Program} {f : Func} {q h a z t : Start} {stop : Post.Config}

structure Spent (p : Schema.Program) (z : Start) (stop : Post.Config) (t : Start) : Prop where
  before : Post.Trace p budget childId [55,56,0] z.ctrl stop
  result : stop.ticks = 112 ∧ Post.here stop.live.stack = some 59
  release : Post.Trace p budget childId [59,60,0,0,32] stop t.ctrl
  tick : t.ctrl.ticks = 114
  top : ∃ l code, t.ctrl.live.stack = [.loop l .top false,.block ⟨code,22⟩] ∧ l.site = 32
  issued : Post.restore (back z childId) childId =
    some (HostSpawn.reply (cells.parent 1 1) request childId)
  call : EchoDetach.run p (HostSpawn.reply (cells.parent 1 1) request childId) =
    some (childId,cells.parent 1 1)
  restored : parentSlots t = some (cells.parent 1 1)
  converted : Post.firstFrame (Post.working (back z childId) childId) = some (Post.atLimit childId)
  kept : (Post.atLimit childId).slots 37 = some (.variant 4 0 [.task 2]) ∧
    HostSpawn.permits (Post.atLimit childId) (.worker 2 14)
  consumed : Post.secondFrame (Post.atLimit childId) = some (childId,Post.source)
  cleared : ∀ tag, ¬ HostSpawn.permits Post.source (.worker 2 tag)
  separate : Separate (back z childId) ∧ Separate (Post.suspended z childId stop) ∧ Separate t
  frame : t.aux = fixed
  mem : t.data = z.data
  worker : ∀ r : Table, (r.resume 1 10 t).tasks.read 2 = r.tasks.read 2

private theorem issued (x : Start) (aux : x.aux = (Post.issuedTo childId).slots)
    (socket : (store x).locals[27]? = some (number 1 .I64))
    (tag : (store x).locals[21]? = some (number 1 .U64)) :
    Post.restore x childId = some (HostSpawn.reply (cells.parent 1 1) request childId) := by
  have same : (attach x 1 1).slots = (HostSpawn.reply (cells.parent 1 1) request childId).slots := by
    funext i
    by_cases eq : i = 35
    · subst i; simp [attach,aux,Post.issuedTo,HostSpawn.reply,EchoSpawn.request,setSlot,request]
    · simp only [attach,aux,Post.issuedTo,HostSpawn.reply,EchoSpawn.request,setSlot,if_neg eq,request,
        EchoParent.Cells.parent,Post.source,fixed] <;> rfl
  simp only [Post.restore,parentSlots,socket,tag,Option.bind_eq_bind,Option.pure_def]
  exact congrArg (fun slots => some (HostSpawn.Snapshot.mk slots
    (SharedCells.resume Post.source.grants 14 childId))) same

theorem detached (init : Accepted p f q h a z)
    (ok : turn p (back z childId) = some (stop,t)) : Spent p z stop t := by
  have agree : (back z childId).aux = (Post.issuedTo childId).slots := by
    simp only [back,init.same,init.frame]
    rfl
  have free : Separate (back z childId) := by
    intro i has
    by_cases eq : i = 35
    · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp init.room).1
    · simp [back,setSlot,eq,init.same] at has
      simp [back,store,init.mem]
      exact init.separate i has
  have same : Post.working (back z childId) childId = Post.issuedTo childId :=
    congrArg (fun slots => HostSpawn.Snapshot.mk slots (Post.issuedTo childId).grants) agree
  obtain ⟨first,last⟩ := Post.splitAtLimit childId
  simp only [turn,same,first,last,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,⟨cert,room⟩,stop,before,_,result,c,after,_,⟨⟨_,tick⟩,top⟩,rfl,rfl⟩ := ok
  obtain ⟨mid,doneAt⟩ := Post.disjoint (z := z) room free agree stop c
  have socket : (store (back z childId)).locals[27]? = some (number 1 .I64) := by
    simp only [back,store,init.mem]; exact init.socket
  have parent : (store (back z childId)).locals[21]? = some (number 1 .U64) := by
    simp only [back,store,init.mem]; exact init.poll.parent
  have holes : EchoDetach.Free (cells.parent 1 1) := ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  have call := EchoDetach.routed cert holes (cells.args 1 1) childId
    (fun i _ => EchoParent.fresh cells 1 1 i)
  obtain ⟨held,right,spent⟩ := Post.keepsRight 2
  refine ⟨Post.traced before,result,Post.traced after,tick,?_,issued _ agree socket parent,
    call,?_,same ▸ first,⟨held,right⟩,last,spent,⟨free,mid,doneAt⟩,rfl,rfl,?_⟩
  · simp only [Post.finished,childId,Option.isSome_some,if_true] at top
    split at top <;> try contradiction
    rename_i l outer stack
    obtain ⟨site,pc⟩ := Bool.and_eq_true_iff.mp top
    exact ⟨l,outer.body,by rw [← beq_iff_eq.mp pc]; exact stack,beq_iff_eq.mp site⟩
  · change parentSlots (Post.continued z childId c) = _
    change (store (Post.continued z childId c)).locals[27]? = _ at socket
    change (store (Post.continued z childId c)).locals[21]? = _ at parent
    simp only [parentSlots,socket,parent]
    rfl
  · intro r; simp [Tasks.Pool.resume,Tasks.Table.put]

#print axioms detached
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
