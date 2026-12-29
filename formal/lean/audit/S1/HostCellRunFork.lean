import HostCellRunIssue

/-! Fire the second decoded spawn with the first task still in the
    table. The second worker uses identifier three. Refusal does not
    reserve an identifier. Both branches preserve task two and the cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {a : Table}
    {parent next last child worker : Start} {bytes : List UInt8}

def check (bytes : List UInt8) : Option (Schema.Program × Chain × Start × Start × Start) := do
  let (p,s,next,last) ← inspect bytes
  let worker ← Child.spawn p root.budget last cells 1 0
  return (p,s,next,last,worker)

def Answer (a : Table) (last worker : Start) (yes : Bool) : Prop :=
  let r := resultPool a last worker yes
  let j := if yes then some 3 else none
  r.tasks.read 1 = some (.live 10 (back last j)) ∧
  r.tasks.read 2 = a.tasks.read 2 ∧
  r.tasks.read 3 = (if yes then some (.live 14 worker) else none) ∧
  r.tasks.next = (if yes then 4 else 3) ∧
  r.cells = a.cells ∧ (back last j).aux 35 = some (HostSpawn.answer j) ∧
  Separate (back last j) ∧ (∀ i, i ≠ 35 → (back last j).aux i = fixed i)

theorem answers (frame : last.aux = fixed) (free : Separate last) (hole35 : hole last 35 = true)
    (size : a.tasks.next = 3) (openSlot : a.tasks.read 3 = none) (worker : Start) (yes : Bool) :
    Answer a last worker yes := by
  have sep (j : Option Nat) : Separate (back last j) := by
    intro i has
    by_cases eq : i = 35
    · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hole35).1
    · simp [back,setSlot,eq] at has
      exact free i has
  have other (j : Option Nat) (i : Nat) (ne : i ≠ 35) : (back last j).aux i = fixed i :=
    (slot_frame _ _ ne).trans (congrFun frame _)
  unfold Answer
  cases yes
  · exact ⟨rfl,rfl,openSlot,size,rfl,rfl,sep _,other _⟩
  · simp only [resultPool,Tasks.Rights.fork,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,size]
    exact ⟨rfl,rfl,rfl,rfl,trivial,rfl,sep _,other _⟩

theorem branch (atParent : a.tasks.read 1 = some (.live 10 parent))
    (action : (host p o).dispatch parent = .spawn 14 worker (back last)) (out : Choices.State) :
    Choices.Chosen (host p o) a 1 out ↔ ∃ yes, out = .running (resultPool a last worker yes) := by
  constructor
  · rintro ⟨_,_,found,fire⟩
    rw [atParent] at found
    cases found
    rw [action] at fire
    cases fire with
    | spawnNo => exact ⟨false,rfl⟩
    | spawnYes => exact ⟨true,rfl⟩
  · rintro ⟨yes,rfl⟩
    refine ⟨_,_,atParent,?_⟩
    rw [action]
    cases yes
    · exact .spawnNo
    · exact .spawnYes

theorem secondFork (ok : check bytes = some (p,s,next,last,worker))
    (one : o 0 = true) (two : o 1 = true) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ Both p s o next last ∧
    Child.spawn p root.budget last cells 1 0 = some worker ∧
    ∃ a child, Tasks.Reachable (host p o) (.running s.firstPool) (.running a) ∧
      a.tasks.read 2 = some (.live 14 child) ∧ a.tasks.next = 3 ∧
      (∃ header launch z, Scheduled p o s header launch z child) ∧
      a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
      (∀ i, i ≠ 1 → i ≠ 2 → a.tasks.read i = none) ∧
      (∀ out, Choices.Chosen (host p o) a 1 out ↔ ∃ yes, out = .running (resultPool a last worker yes)) ∧
      ∀ yes, Answer a last worker yes ∧
        Tasks.Reachable (host p o) (.running s.firstPool) (.running (resultPool a last worker yes)) := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨p,s,next,last,read,worker,born,rfl,rfl,rfl,rfl,rfl⟩ := ok
  obtain ⟨unique,both⟩ := twiceFromBytes read one two
  refine ⟨unique,both,born,?_⟩
  obtain ⟨header,launch,z,child,stop,final,f,h,fn,⟨_,_,entry⟩,ran,post,second,_⟩ := both
  let parent := Post.suspended z (some 2) stop
  let r := resultPool (incoming s o launch) z child true
  let a := r.resume 1 10 parent
  have active : a.tasks.read 1 = some (.live 10 parent) := rfl
  have run : Tasks.Reachable (Decision.host p o) (.running s.firstPool) (.running a) := by
    have prior := Choices.prefixRun (service := WorkerTurn.handle p) post.reached
    have advance : (Choices.legacy p o).dispatch (back z (some 2)) = .next parent :=
      Post.FromSpawn.dispatch (yes := true) post h.callerId h.memory
    refine .step prior (.schedule post.active ?_)
    simp only [Decision.host,Choices.machine,advance]
    exact .next
  have ready := branch active (issued h entry fn post ran second born)
  refine ⟨a,child,liftRun run,rfl,rfl,⟨_,_,_,h⟩,WorkerTurn.resident s o,?_,ready,fun yes => ⟨?_,?_⟩⟩
  · exact (((Choices.incomingOnly (s := s) (o := o) (a := launch)).fork rfl z child).left parent).vacant
  · exact answers second.frame.1 second.frame.2.1 second.frame.2.2 rfl rfl _ _
  · obtain ⟨_,_,live,fire⟩ := (ready _).mpr ⟨yes,rfl⟩
    exact .step (liftRun run) (.schedule live fire)

#print axioms answers
#print axioms branch
#print axioms secondFork
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
