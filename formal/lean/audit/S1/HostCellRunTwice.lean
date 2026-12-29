import HostCellRunBudget

/-! After a granted fork, the reviewed zero limit keeps the parent
    accepting sockets. Reuse the ordinary store and host history after
    the actual detach, including the original allocation cursor. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def budget : Raw.Budget := {root.budget with steps := 84}
def sites : List Nat := [32,0,32] ++ acceptSites

variable {p : Schema.Program} {b : Raw.Budget} {f : Func} {o : Heap.Oracle}
    {c t : Fuel.Ctrl} {m v : Memory} {n : Nat} {q z : Start} {ops : List EchoShared.Op}

theorem effects (moves : Live Raw.machine (generic o) p f b n c m t v) :
    ∃ xs : Fuel.Tape, xs.length = n ∧ Raw.run Raw.machine p b c xs = (.running,t) := by
  induction moves with
  | here => exact ⟨[],rfl,rfl⟩
  | @more n c _ _ _ d go _ ih =>
    obtain ⟨xs,len,run⟩ := ih
    exact ⟨d.advice::xs,congrArg Nat.succ len,by simpa only [Raw.run,go.2.2.1,Raw.continuing,if_true] using run⟩

theorem instructions (moves : Visits p b q ops z) :
    Raw.run Raw.machine p b q.ctrl (List.replicate ops.length {}) = (.running,z.ctrl) := by
  induction moves with
  | nil => rfl
  | cons _ _ _ _ step _ ih =>
    simpa only [List.length_cons,List.replicate_succ,Raw.run,step,Raw.continuing,if_true] using ih

def poised (q : Start) : Bool :=
  atLoop q 10 79 && poll q 2 && q.data.host.world.history.length == 5 &&
    (store q).locals[26]? == some (number 1 .I64) && (store q).locals[27]? == some (number 1 .I64) &&
    sharedCopy q && [31,32,33,34,35].all (hole q)

def resume (p : Schema.Program) (f : Func) (parent : Start) : Option (Start × Start) := do
  let next ← runPathAt budget p f sites parent
  guard (poised next)
  let atSpawn ← route p budget next EchoShared.launch
  guard (atSpawn.ctrl.ticks == 84 && place Raw.machine atSpawn.ctrl.live.stack == 55 && hole atSpawn 35)
  return (next,atSpawn)

structure Second (p : Schema.Program) (f : Func) (o : Heap.Oracle) (parent next atSpawn : Start) : Prop where
  ordinary : RouteAt budget p f o sites parent next
  position : InLoop next 10 79
  accepted : EchoParent.Poll (store next) 1 0 0 2
  socket : (store next).locals[27]? = some (number 1 .I64)
  events : next.data.host.world.history.length = 5
  copy : sharedCopy next = true
  free : ∀ i ∈ [31,32,33,34,35], hole next i = true
  transfer : Visits p budget next EchoShared.launch atSpawn
  ready : atSpawn.ctrl.ticks = 84 ∧ place Raw.machine atSpawn.ctrl.live.stack = 55
  memory : atSpawn.data = next.data ∧ atSpawn.data.next = parent.data.next ∧
    atSpawn.data.stock = parent.data.stock
  frame : atSpawn.aux = fixed ∧ Separate atSpawn ∧ hole atSpawn 35 = true
  actual : ∃ ys : Fuel.Tape, ys.length = 24 ∧ Raw.run Raw.machine p budget parent.ctrl ys =
    (.running,atSpawn.ctrl)

theorem recovered {parent next atSpawn : Start} (held : parent.aux = fixed) (free : Separate parent)
    (ok : resume p f parent = some (next,atSpawn)) (o : Heap.Oracle) :
    Second p f o parent next atSpawn := by
  simp only [resume,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨next,ran,_,arrived,atSpawn,path,_,⟨cost,room⟩,rfl,rfl⟩ := ok
  simp only [poised,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at arrived
  obtain ⟨⟨⟨⟨⟨⟨active,poll⟩,events⟩,_⟩,socket⟩,copy⟩,holes⟩ := arrived
  have walk := tracedAt held free ran o
  obtain ⟨live,sep,aux,cursor,stock⟩ := walk.result
  obtain ⟨visits,data,frame⟩ := visited path
  obtain ⟨xs,len,run⟩ := effects live
  refine ⟨walk,position active,(polling poll (by decide)).1,socket,events,copy,holes,visits,cost,
    ⟨data,by rw [data,cursor],by rw [data,stock]⟩,
    ⟨frame.trans (aux.trans held),?_,room⟩,xs ++ List.replicate EchoShared.launch.length ({} : Raw.Advice),?_,?_⟩
  · intro i present
    rw [frame] at present
    simp only [store,data]
    exact sep i present
  · rw [List.length_append,len,List.length_replicate]; rfl
  · rw [Raw.splice,run]
    exact instructions visits

#print axioms effects
#print axioms instructions
#print axioms recovered
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
