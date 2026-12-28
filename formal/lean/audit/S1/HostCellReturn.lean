import HostCellReturnFrame
import HostCellScheduled

/-! Start only with the parent returned by the real spawn selection.
    The worker right used by detach is the one in the selected spawn
    reply. A separate continuation gets two more ticks. Nothing here
    advances the worker, closes a socket or extends the entry fuel. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def selected (yes : Bool) : Task := if yes then some 2 else none

def validate (p : Schema.Program) (z : Start) (j : Task) : Option (Config × Config) := do
  guard (EchoDetach.check p && room z)
  check p j z.ctrl

/-- The step-limited parent has executed only the initial part of the
    conversion. Its successor requires a separate larger budget. -/
def initialPart (p : Schema.Program) (j : Task) (q : Start) : Option Start := do
  guard (EchoDetach.check p && room q)
  let c ← walk p root.budget j (before j) q.ctrl
  let t ← firstFrame (working q j)
  return ⟨c,q.data,t.slots⟩

def extraPart (p : Schema.Program) (j : Task) (q : Start) : Option Start := do
  guard (EchoDetach.check p)
  let c ← walk p longer j (later j) q.ctrl
  let (id,t) ← secondFrame (working q j)
  guard (id == j && t.grants.workers.isEmpty)
  return ⟨c,q.data,t.slots⟩

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z child : Start}
  {j : Task} {stop final : Config}

theorem parts (r : Table)
    (start : Separate (back z j))
    (held : (back z j).aux 35 = some (HostSpawn.answer j))
    (other : ∀ i, i ≠ 35 → (back z j).aux i = fixed i)
    (ok : validate p z j = some (stop,final)) :
    Path p j (back z j).ctrl stop final ∧
    working (back z j) j = issuedTo j ∧
    EchoDetach.run p (working (back z j) j) = some (j,released j) ∧
    initialPart p j (back z j) = some (suspended z j stop) ∧
    Separate (suspended z j stop) ∧
    working (suspended z j stop) j = atLimit j ∧
    extraPart p j (suspended z j stop) = some (continued z j final) ∧
    Separate (continued z j final) ∧
    (∀ tag, ∀ i, ¬ HostSpawn.permits (released j) (.worker i tag)) ∧
    (r.resume 1 10 (continued z j final)).tasks.read 2 = r.tasks.read 2 := by
  simp only [validate,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,⟨cert,slots⟩,run⟩ := ok
  have original := checked run
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨stop,prefixRun,_,_,_,_,final,extra,_,_,rfl,rfl⟩ := run
  have agree : (back z j).aux = (issuedTo j).slots := by
    funext i
    by_cases eq : i = 35
    · subst i; exact held
    · rw [other i eq]
      exact (slot_frame fixed (some (HostSpawn.answer j)) eq).symm
  have same : working (back z j) j = issuedTo j :=
    congrArg (fun x => HostSpawn.Snapshot.mk x (issuedTo j).grants) agree
  have roomAt : room (back z j) = true := slots
  have atMid : working (suspended z j stop) j = atLimit j := by cases j <;> rfl
  obtain ⟨mid,endAt⟩ := disjoint slots start agree stop final
  refine ⟨original,same,by rw [same]; exact routed cert j,?_,mid,atMid,?_,endAt,?_,?_⟩
  · have pre : walk p root.budget j (before j) (back z j).ctrl = some stop := prefixRun
    simp [initialPart,cert,roomAt,pre,same,(splitAtLimit j).1,guard,suspended]
    rfl
  · have post : walk p longer j (later j) (suspended z j stop).ctrl = some final := extra
    simp [extraPart,cert,post,atMid,(splitAtLimit j).2,guard,(returnRights j).2.2.2.2.2,source,continued]
    rfl
  · intro tag i
    rw [HostSpawn.permits,(returnRights j).2.2.2.2.2]
    rintro (⟨h,_,eq⟩ | ⟨w,mem,_⟩)
    · cases eq
    · cases mem
  · simp [Tasks.Pool.resume,Tasks.Table.put]

def stage (run : Start → Option Start) : Driver emptyObs where
  dispatch q := match run q with
    | some t => .next t
    | none => .fault .invalid
  wrap _ x _ := x

private theorem resume {r : Table} {q t : Start} {run : Start → Option Start}
    (live : r.tasks.read 1 = some (.live 10 q)) (step : run q = some t) :
    Tasks.Step (stage run) (.running r) (.running (r.resume 1 10 t)) ∧
      (r.resume 1 10 t).tasks.read 1 = some (.live 10 t) := by
  constructor
  · refine .schedule live ?_
    simp only [stage,step]
    exact .next
  · simp [Tasks.Pool.resume,Tasks.Table.put]

structure FromSpawn (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (r : Table)
    (z : Start) (j : Task) (stop final : Config) : Prop where
  reached : Tasks.Reachable (combined p o (rest p (locateAt p o))) (.running s.firstPool) (.running r)
  active : r.tasks.read 1 = some (.live 10 (back z j))
  started : (back z j).ctrl.ticks = 62
  path : Path p j (back z j).ctrl stop final
  reply : working (back z j) j = issuedTo j
  detached : EchoDetach.run p (working (back z j) j) = some (j,released j)
  prefixRun : initialPart p j (back z j) = some (suspended z j stop)
  paused : Tasks.Step (stage (initialPart p j)) (.running r)
    (.running (r.resume 1 10 (suspended z j stop)))
  pausedSeparate : Separate (suspended z j stop)
  pausedRights : working (suspended z j stop) j = atLimit j
  extra : extraPart p j (suspended z j stop) = some (continued z j final)
  resumed : Tasks.Step (stage (extraPart p j)) (.running (r.resume 1 10 (suspended z j stop)))
    (.running ((r.resume 1 10 (suspended z j stop)).resume 1 10 (continued z j final)))
  separate : Separate (continued z j final)
  noRights : ∀ tag i, ¬ HostSpawn.permits (released j) (.worker i tag)
  unchanged : ((r.resume 1 10 (suspended z j stop)).resume 1 10 (continued z j final)).tasks.read 2 =
    r.tasks.read 2
  cells : r.cells = (s.finished o).cells
  data : (continued z j final).data = z.data

theorem fromSpawn (h : Scheduled p o s header launch z child)
    (yes : Bool) (ok : validate p z (selected yes) = some (stop,final)) :
    let r := resultPool (incoming s o launch) z child yes
    FromSpawn p o s r z (selected yes) stop final ∧
    r.tasks.read 2 = (if yes then some (.live 14 child) else none) := by
  intro r
  obtain ⟨hit,registry,live,worker,_,sep,_,slot,others⟩ := h.selected yes
  obtain ⟨trace,reply,detach,run,free,held,next,valid,gone,_⟩ := parts r sep slot others ok
  obtain ⟨paused,atMid⟩ := resume live run
  obtain ⟨resumed,_⟩ := resume atMid next
  refine ⟨⟨hit,live,h.control,trace,reply,detach,run,paused,free,held,next,resumed,valid,gone,
    ?_,registry,rfl⟩,worker⟩
  simp [Tasks.Pool.resume,Tasks.Table.put]

#print axioms fromSpawn
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Post
