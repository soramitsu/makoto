import HostCellSetup
import HostCellVisit
import HostCellAtLaunch

/-! Dispatch at the actual parent cursor. The three setup commands
    decline this instruction, so the launch continuation receives the
    live mutex and counter without performing another allocation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z : Start}

theorem Arrived.delegate (h : Arrived p s header launch o) (rest : Start → Act) :
    (combined p o rest).dispatch launch = rest launch := by
  have miss : advance p root.budget launch (.zero 18 13 23) = none := by
    cases eq : advance p root.budget launch (.zero 18 13 23) with
    | none => rfl
    | some ctrl =>
      obtain ⟨w,k,stmt,next,stack,atStmt,read⟩ := h.copy
      obtain ⟨_,_,⟨u,l,other,after,here,fetch,bad⟩,_⟩ := stepped eq
      rw [stack] at here
      cases here
      rw [atStmt] at fetch
      cases fetch
      rw [read] at bad
      contradiction
  have no : atomic p root.budget launch 3 = none := by simp [atomic,miss]
  have counter : counterAct p root.budget o launch 3 = none := by
    unfold counterAct
    rw [h.frame]; exact no
  simp only [combined,h.frame,counter]
  rfl

def resultPool (r : Table) (z child : Start) : Bool → Table
  | false => r.resume 1 10 (back z none)
  | true => Tasks.Rights.fork r 1 10 (back z (some r.tasks.next)) 14 child

def dispatch (locate : Start → Option (Start × Start)) (q : Start) : Act :=
  match locate q with
  | some (next,child) => .spawn 14 child (back next)
  | none => .fault .invalid

def incoming (s : Chain) (o : Heap.Oracle) (launch : Start) := (s.finished o).resume 1 10 launch

theorem Arrived.branches {locate : Start → Option (Start × Start)} {child : Start}
    (h : Arrived p s header launch o) (ok : locate launch = some (z,child)) (yes : Bool) :
    let r := incoming s o launch
    let final := resultPool r z child yes
    Tasks.Step (combined p o (dispatch locate)) (.running r) (.running final) ∧
    final.cells = (s.finished o).cells ∧
    final.tasks.read 1 = some (.live 10 (back z (if yes then some 2 else none))) ∧
    final.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
    final.tasks.next = (if yes then 3 else 2) := by
  have live : (incoming s o launch).tasks.read 1 = some (.live 10 launch) := rfl
  refine ⟨.schedule live ?_,?_⟩
  · rw [h.delegate,dispatch,ok]
    cases yes
    · exact .spawnNo
    · exact .spawnYes
  · cases yes <;> exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms Arrived.branches
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
