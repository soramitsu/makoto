import HostTypedDetachRun

/-! Use the registered cells of the checked constructor run. Projection
    keeps both the typed payloads and the fresh cursor. Shared tickets
    can lock the existing mutex but can never destroy either cell. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema HostLive.StaticFlow.CellStep
open Mutex (Start)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (root)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {V : Type} {p : Schema.Program} {b : Raw.Budget} {codes : Codes V}
    {q u c : Post.Config} {ad : Raw.Advice} {i : Nat}

open HostLive.StaticFlow.Worker.Joint.Single (cells)
open Raw.Full (Value)
variable {s : Mutex.Chain} {o : Heap.Oracle} {header launch z child : Start}
    {stop final : Post.Config} {yes : Bool}

def registry (s : Mutex.Chain) (o : Heap.Oracle) (launch : Start)
    (seed : Seed) (now : Nat) (log : List (Nat × Network.Reply Raw.Full.Value)) :
    Context Raw.Full.Value :=
  ⟨seed,now,Cells.project (incoming s o launch),log⟩

def Shared (q : HostSpawn.Snapshot) :=
  HostSpawn.permits q (.cell 1 .mutex 2 false) ∧
  HostSpawn.permits q (.cell 2 .atomic 3 false) ∧
  ∀ i k tag, ¬HostSpawn.permits q (.cell i k tag true)

private theorem sharedRight (q : HostSpawn.Snapshot)
    (same : q.grants.cells = [cells.mu,cells.atom]) : Shared q := by
  refine ⟨.inl ⟨cells.mu,?_,rfl⟩,.inl ⟨cells.atom,?_,rfl⟩,fun _ _ _ => SharedCells.noDestruction⟩
  all_goals simp [same]

def Lockable (h : Cells.Store Raw.Full.Value) : Prop :=
  h 1 = some (some (EchoLock.stats 0 0)) ∧ h 2 = some (some (EchoCounter.word 0)) ∧
  ∀ next, ∃ held after, Cells.lock h 1 = some (EchoLock.stats 0 0,held) ∧
    Cells.lock held 1 = none ∧ Cells.take held 1 = none ∧
    Cells.unlock held 1 next = some after ∧ Cells.unlock after 1 next = none ∧
    after = Cells.write h 1 (some (some next))

theorem registered (h : Scheduled p o s header launch z child) (yes : Bool) :
    let r := incoming s o launch
    let t := resultPool r z child yes
    t.cells.next = 3 ∧ Cells.project t = Cells.project r ∧ Lockable (Cells.project t) := by
  obtain ⟨_,same,_⟩ := h.selected yes
  obtain ⟨_,mu,atom,new,_⟩ := Mutex.contents s o (Mutex.joined h.approach.joined)
  let r := incoming s o launch
  let t := resultPool r z child yes
  have exactCells : t.cells = (s.finished o).cells := same
  have old : Cells.project t 1 = some (some (EchoLock.stats 0 0)) := by
    simp [Cells.project,exactCells,mu]
  have counter : Cells.project t 2 = some (some (EchoCounter.word 0)) := by
    simp [Cells.project,exactCells,atom]
  have matchCells : t.cells = r.cells := same
  refine ⟨(congrArg (·.next) exactCells).trans new,?_,old,counter,?_⟩
  · change Cells.project t = Cells.project r
    funext i
    simp [Cells.project,matchCells]
  · exact Cells.exclusive _ _ _ old

def Captures (child : Start) : Prop :=
  let w := HostSpawn.worker request54
  child.aux 1 = w.slots 1 ∧ child.aux 2 = w.slots 2 ∧
  child.aux 1 = some (.shared (.mutex 1)) ∧ child.aux 2 = some (.shared (.atomic 2)) ∧
  (store child).locals[1]? = some Raw.Full.empty ∧ (store child).locals[2]? = some Raw.Full.empty ∧
  Shared w ∧ ∀ id tag, ¬HostSpawn.permits w (.worker id tag)

theorem captured (h : Scheduled p o s header launch z child) : Captures child := by
  have eq := (checkedChild h).2.1
  rw [eq]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,sharedRight _ rfl,?_⟩
  rintro id tag (⟨_,_,bad⟩ | ⟨_,mem,_⟩)
  · cases bad
  · cases mem

def Owned (p : Schema.Program) (z : Start) (yes : Bool) (stop final : Post.Config) : Prop :=
  let j := Post.selected yes
  let mid := Post.suspended z j stop
  let done := Post.continued z j final
  let answer := HostSpawn.reply (cells.parent 1 0) request54 j
  Post.restore (Mutex.Accept.back z j) j = some answer ∧
  Shared answer ∧ Shared (Post.working mid j) ∧
  (∀ i tag, HostSpawn.permits (Post.working mid j) (.worker i tag) ↔
    yes = true ∧ i = 2 ∧ tag = 14) ∧
  (yes = true → mid.aux 37 = some (.variant 4 0 [.task 2])) ∧
  (∃ after, EchoDetach.run p answer = some (j,after) ∧
     parentSlots done = some after ∧ Shared after ∧
     ∀ tag i, ¬HostSpawn.permits after (.worker i tag)) ∧
  done.aux 12 = some (.shared (.mutex 1)) ∧ done.aux 17 = some (.shared (.atomic 2)) ∧
  done.aux 35 = none ∧ done.aux 39 = none ∧ Separate done ∧ done.data = z.data

theorem owned (h : Scheduled p o s header launch z child)
    (ok : Post.validate p z (Post.selected yes) = some (stop,final)) :
    Owned p z yes stop final := by
  obtain ⟨restored,after,detached,returned,same⟩ := Post.matched h yes ok
  obtain ⟨path,_⟩ := Post.fromSpawn h yes ok
  refine ⟨restored,sharedRight _ ?_,sharedRight _ ?_,?_,?_,
    ⟨after,detached,returned,sharedRight _ (congrArg (·.cells) same),?_⟩,
    ?_,?_,?_,?_,path.separate,path.data⟩
  · cases yes <;> rfl
  · cases yes <;> rfl
  · intro i tag
    constructor
    · rintro (⟨_,_,bad⟩ | ⟨w,mem,eq⟩)
      · cases bad
      cases yes with
      | false => cases mem
      | true =>
        change w ∈ [(2,14)] at mem
        cases List.mem_singleton.mp mem
        cases eq
        exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact .inr ⟨(2,14),List.mem_singleton_self _,rfl⟩
  · intro eq; subst yes; rfl
  · intro tag i
    rw [HostSpawn.permits,same]
    rintro (⟨_,_,bad⟩ | ⟨_,mem,_⟩)
    · cases bad
    · cases mem
  all_goals cases yes <;> rfl

#print axioms registered
#print axioms captured
#print axioms owned
end Makoto.S1.Cooperative.Network.Typed.Detach
