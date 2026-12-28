import HostEchoChild
import HostCellArguments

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

def rest (p : Schema.Program) (locate : Locate) (q : Start) : Act :=
  if q.ctrl.ticks == 38 then
    match ordinary p q with
    | some (_,t) => .next t
    | none => .fault .invalid
  else if q.ctrl.live.fid == 14 then
    match Child.enter p root.budget q with
    | some next => .next next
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
