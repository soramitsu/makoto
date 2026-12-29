import HostEchoChild
import HostCellReturnFrame

/-! Dispatch the ordinary segment only when setup has reached its
    continuation. The 26 steps are checked by the ordinary driver.
    The same scheduler then selects the new parent action at spawn. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Locate := Start → Option (Start × Start)

def ordinary (p : Schema.Program) (q : Start) : Option (Start × Start) := do
  let f ← p.fns[10]?
  let header ← runPath p f setupSites q
  guard (headerCheck header)
  let launch ← runPath p f acceptSites header
  guard (launchCheck launch)
  return (header,launch)

/-- The two registered handles and the optional task are the only
    auxiliary entries in the 48 parent slots. Launch also requires a
    vacant destination. Conversion checks the actual reply in slot 35. -/
def parentClear (slots : S1.Frame) : Bool :=
  (List.range 48).all fun i => i == 12 || i == 17 || i == 35 || (slots i).isNone

theorem parentClearAt {slots : S1.Frame} (ok : parentClear slots = true)
    (i : Nat) (hi : i < 48) (mu : i ≠ 12) (atom : i ≠ 17) (task : i ≠ 35) :
    slots i = none := by
  simpa [mu,atom,task] using List.all_eq_true.mp ok i (List.mem_range.mpr hi)

/-- The spawn and reply turns leave ordinary memory unchanged. The
    temporary clone slots and task destination cannot carry ordinary
    data in parallel with the auxiliary ownership frame. -/
def parentData (d : Memory) : Bool :=
  let calls := d.host.calls
  let s := calls.live.store
  d.next == 2 && calls.live.fid == 10 && calls.saved.isEmpty &&
    calls.live.views.isEmpty && calls.live.back.isEmpty && s.tickets.isEmpty &&
    d.host.world.history.length == 4 && vacant d &&
    s.locals[21]? == some (number 0 .U64) && s.locals[26]? == some (number 1 .I64) &&
    s.locals[27]? == some (number 1 .I64) &&
    [31,32,33,34,35].all (fun i => s.locals[i]? == some Raw.Full.empty)

/-- The child entry and closure have four arguments. Check every
    surplus slot in the supported frame window before projecting it. -/
def clearAfterArgs (slots : S1.Frame) : Bool :=
  (List.range' 4 44).all (fun i => (slots i).isNone)

theorem vacantAfterArgs {slots : S1.Frame} (ok : clearAfterArgs slots = true)
    (i : Nat) (lo : 4 ≤ i) (hi : i < 48) : slots i = none := by
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp ok i (by
    rw [List.mem_range'_1]; exact ⟨lo,hi⟩))

namespace Post

/-- The step-limited parent has executed only the initial part of the
    conversion. Its successor requires a separate larger budget. -/
def initialPart (p : Schema.Program) (j : Task) (q : Start) : Option Start := do
  guard (EchoDetach.check p && room q)
  let c ← walk p root.budget j (before j) q.ctrl
  let t ← firstFrame (working q j)
  return ⟨c,q.data,t.slots⟩

/-- Read the optional task from the reply. The continuation receives no
    grant bit from the scheduler or the verification input. -/
def convert (p : Schema.Program) (q : Start) : Option Start := do
  guard (q.ctrl.live.fid == 10 && parentClear q.aux && parentData q.data)
  let some (.shared (.mutex 1)) := q.aux 12 | none
  let some (.shared (.atomic 2)) := q.aux 17 | none
  let j ← match q.aux 35 with
    | some (.optional none) => some none
    | some (.optional (some (.task 2))) => some (some 2)
    | _ => none
  initialPart p j q

end Post

/-- The fetched closure must contain exactly the copy/move plan of the
    checked declaration, followed by its unit return. -/
def workerCall (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | [.block ⟨[⟨.Call none (.Fn 7) args [],0,_⟩,⟨.Return none,1,_⟩],0⟩] =>
    decide (args.mapM Closure.decode = some (Closure.plan EchoClosure.types))
  | _ => false

/-- This worker belongs to the two fresh cells registered before the first
    accept. The four arguments exhaust the closure frame. The call consumes
    one of the two remaining depth slots. -/
def workerTurn (p : Schema.Program) (q : Start) : Option Start := do
  let some (.shared (.mutex m)) := q.aux 1 | none
  let some (.shared (.atomic a)) := q.aux 2 | none
  guard (workerCall q && m == Worker.Joint.Single.cells.mutexId && a == Worker.Joint.Single.cells.counterId &&
    q.data.next == 2 && (store q).locals == (Child.scalars 1 0).locals && clearAfterArgs q.aux)
  let next ← Child.enter p root.budget q
  guard (next.data.host.calls.room == root.budget.depth - 2)
  return next

theorem workerClear {p : Schema.Program} {q w : Start}
    (ok : workerTurn p q = some w) : q.aux 12 = none ∧ q.aux 17 = none := by
  unfold workerTurn at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  have clean := ok.choose_spec.1.2
  exact ⟨vacantAfterArgs clean 12 (by decide) (by decide),
    vacantAfterArgs clean 17 (by decide) (by decide)⟩

def rest (p : Schema.Program) (locate : Locate) (q : Start) : Act :=
  if q.ctrl.ticks == 38 then
    match ordinary p q with
    | some (_,t) => .next t
    | none => .fault .invalid
  else if q.ctrl.live.fid == 14 then
    match workerTurn p q with
    | some next => .next next
    | none => .fault .invalid
  else if q.ctrl.ticks == 62 then
    match Post.convert p q with
    | some t => .next t
    | none => .fault .invalid
  else dispatch locate q

def starts (p : Schema.Program) (q : Start) :=
  q.ctrl.ticks == 38 && (atomic p root.budget q 3).isNone

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z : Start}
  {locate : Locate} {child : Start}

theorem Arrived.ordinary (h : Arrived p s header launch o)
    (path : approach p s = some (header,launch)) (go : starts p (s.success grant) = true)
    (locate : Locate) :
    (combined p o (rest p locate)).dispatch (s.success o) = .next launch := by
  have ready := Mutex.joined h.joined
  have frame : (s.success grant).aux = fixed :=
    (ready.first.complete grant s.ctrl s.next s.yes).2
  obtain ⟨time,skip⟩ := Bool.and_eq_true_iff.mp go
  have no : counterAct p root.budget o (s.success grant) 3 = none := by
    unfold counterAct
    rw [frame]
    exact Option.isNone_iff_eq_none.mp skip
  have steps : Accept.ordinary p (s.success grant) = some (header,launch) := path
  rw [same ready o]
  simp only [combined,frame,no]
  change rest p locate (s.success grant) = _
  simp only [rest,time,if_true,steps]

theorem Arrived.scheduler (h : Arrived p s header launch o)
    (path : approach p s = some (header,launch)) (go : starts p (s.success grant) = true)
    (ok : locate launch = some (z,child)) (yes : Bool) :
    let m := combined p o (rest p locate)
    let r := incoming s o launch
    let final := resultPool r z child yes
    Tasks.Reachable m (.running s.firstPool) (.running final) ∧
    final.cells = (s.finished o).cells ∧
    final.tasks.read 1 = some (.live 10 (back z (if yes then some 2 else none))) ∧
    final.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
    final.tasks.next = (if yes then 3 else 2) := by
  intro m r final
  have ready := Mutex.joined h.joined
  have prefixRun := ready.run o (rest p locate)
  simp only [terminal,h.one,h.two,Bool.true_and,if_true] at prefixRun
  have accepted : Tasks.Reachable m (.running s.firstPool) (.running r) := by
    refine .step prefixRun (.schedule (contents s o ready).1 ?_)
    rw [h.ordinary path go]
    exact .next
  refine ⟨.step accepted ?_,(h.branches ok yes).2⟩
  have live : r.tasks.read 1 = some (.live 10 launch) := rfl
  refine .schedule live ?_
  have current : m.dispatch launch = .spawn 14 child (back z) := by
    dsimp only [m]
    rw [h.delegate]
    simp [rest,h.atCopy.ticks,h.atCopy.fid,dispatch,ok]
  rw [current]
  cases yes
  · exact .spawnNo
  · exact .spawnYes

#print axioms Arrived.scheduler
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
