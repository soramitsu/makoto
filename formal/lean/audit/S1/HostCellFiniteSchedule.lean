import HostCellFiniteFork
import HostCellChoicesRows

/-! Schedule the finite parent at the post-constructor cursor. Both
    fork answers come from the task semantics. A grant lets the selected
    closure transfer its two handles to the reader. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def act (p : Schema.Program) (q : Start) : Act :=
  if q.ctrl.live.fid == 14 then
    match Child.enter p budget q with
    | some w => .next w
    | none => .fault .invalid
  else dispatch (launch p) q

def host (p : Schema.Program) := machine p (act p)

def pending (p : Schema.Program) (q : Start) : Bool :=
  (counterAct p budget grant q 3).isNone && q.ctrl.live.fid == 10

variable {p : Schema.Program} {f : Func} {q h a z child w : Start}
    {s : Chain} {g : Func} {body : EchoStart.Body}

theorem Setup.issued (t : Setup p s) (due : pending p (s.success grant) = true)
    (go : launch p (s.success grant) = some (z,child)) :
    (host p).dispatch (s.success grant) = .spawn 14 child (back z) := by
  simp only [pending,Option.isNone_iff_eq_none,Bool.and_eq_true,beq_iff_eq] at due
  simp only [host,machine,t.frame,due.1,act,due.2,dispatch,go]
  rfl

theorem alternatives (t : Setup p s)
    (go : (host p).dispatch (s.success grant) = .spawn 14 child (back z))
    (u : Choices.State) :
    Choices.Chosen (host p) (s.finished grant) 1 u ↔
      ∃ yes, u = .running (resultPool (s.finished grant) z child yes) := by
  constructor
  · rintro ⟨_,_,found,fire⟩
    rw [t.resident.1] at found
    cases found
    rw [go] at fire
    cases fire with
    | spawnNo => exact ⟨false,rfl⟩
    | spawnYes => exact ⟨true,rfl⟩
  · rintro ⟨yes,rfl⟩
    refine ⟨_,_,t.resident.1,?_⟩
    rw [go]
    cases yes
    · exact .spawnNo
    · exact .spawnYes


def Answer (p : Schema.Program) (s : Chain) (z child : Start) (yes : Bool) : Prop :=
  let r := resultPool (s.finished grant) z child yes
  let j := if yes then some 2 else none
  Tasks.Reachable (host p) (.running s.firstPool) (.running r) ∧
  r.tasks.read 1 = some (.live 10 (back z j)) ∧
  r.tasks.read 2 = (if yes then some (.live 14 child) else none) ∧
  r.tasks.next = (if yes then 3 else 2) ∧ r.cells = (s.finished grant).cells ∧
  (back z j).aux 35 = some (HostSpawn.answer j) ∧ Separate (back z j) ∧
  ∀ i, i ≠ 35 → (back z j).aux i = fixed i

theorem replies (t : Setup p s) (arr : Accepted p f q h a z)
    (go : (host p).dispatch (s.success grant) = .spawn 14 child (back z)) (yes : Bool) :
    Answer p s z child yes := by
  have frame := arr.same.trans arr.frame
  have sep (j : Option Nat) : Separate (back z j) := by
    intro i has
    by_cases eq : i = 35
    · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp arr.room).1
    · simp [back,setSlot,eq,arr.same] at has
      simp only [back,store,arr.mem]
      exact arr.separate i has
  have other (j : Option Nat) (i : Nat) (ne : i ≠ 35) : (back z j).aux i = fixed i :=
    (slot_frame _ _ ne).trans (congrFun frame _)
  obtain ⟨_,_,read,fire⟩ := (alternatives t go _).2 ⟨yes,rfl⟩
  have reached := Tasks.Reachable.step (t.reached (act p)) (.schedule read fire)
  cases yes <;> exact ⟨reached,rfl,rfl,rfl,rfl,rfl,sep _,other _⟩

theorem transfer (d : Child.Dispatch p g body z budget cells 1 1 child w)
    (entered : Child.enter p budget child = some w) :
    (host p).dispatch child = .next w := by
  obtain ⟨_,_,_,_,_,_,atStart,_⟩ := d.controls
  have hole8 : hole child 8 = false := by
    unfold hole store
    rw [d.caller]
    rfl
  have empty : Mutex.make p budget child = none := by
    simp [Mutex.make,hole8,Calls.guarded]
  have skip : Mutex.dispatch p budget grant child = none := by
    simp [Mutex.dispatch,empty,Mutex.wrap,d.held.1,Child.rights]
  have id : child.ctrl.live.fid = 14 := by rw [atStart]; rfl
  simp only [host,machine,d.held.1,skip,act,id,entered]
  rfl

#print axioms Setup.issued
#print axioms alternatives
#print axioms replies
#print axioms transfer
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
