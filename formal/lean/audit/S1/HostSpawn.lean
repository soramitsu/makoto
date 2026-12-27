import SharedCells
import TaskRegistry
import Values

/-! Carry the caller's address-free locals through the scheduler's actual
    spawn rule. A bundle is the stack's projection to scheduler permissions.
    Only the caller gets the new worker right, in step with the optional
    task value in its destination. Neither branch rolls the argument moves back. -/
namespace Makoto.S1.HostSpawn
open SharedCells Tasks Tasks.Rights
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Snapshot where
  slots : Frame
  grants : Bundle

structure Request where
  dst : Nat
  tag : Tag
  residual : Frame
  entry : Frame
  copies : List Handle

def permits (q : Snapshot) := rights q.grants

def same (x y : Handle) : Bool :=
  x.id == y.id && x.tag == y.tag &&
    match x.kind,y.kind with
    | .mutex,.mutex | .atomic,.atomic => true
    | _,_ => false

theorem sameIff {x y : Handle} : same x y = true ↔ x = y := by
  obtain ⟨i,k,t⟩ := x
  obtain ⟨j,l,u⟩ := y
  cases k <;> cases l <;> simp [same]

def accepts (q : Snapshot) (a : Request) :=
  (a.residual a.dst).isNone && a.copies.all fun h => q.grants.cells.any (same h)

def answer (j : Option TaskId) : Value := .optional (j.map Value.task)

def reply (q : Snapshot) (a : Request) (j : Option TaskId) : Snapshot :=
  ⟨setSlot a.residual a.dst (some (answer j)),SharedCells.resume q.grants a.tag j⟩

def worker (a : Request) : Snapshot := ⟨a.entry,{cells := a.copies}⟩

def issue {X F : Type} (q : Snapshot) (a : Request) : Action Snapshot X F :=
  .spawn a.tag (worker a) (reply q a)

variable {X F : Type} {q : Snapshot} {a : Request}

theorem accepted : accepts q a = true ↔ a.residual a.dst = none ∧ a.copies ⊆ q.grants.cells := by
  simp only [accepts,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,
    List.any_eq_true,sameIff]
  constructor
  · rintro ⟨free,h⟩
    refine ⟨free,fun {v} mem => ?_⟩
    obtain ⟨_,yes,rfl⟩ := h v mem
    exact yes
  · rintro ⟨free,h⟩
    exact ⟨free,fun v mem => ⟨v,h mem,rfl⟩⟩

theorem returned (q : Snapshot) (a : Request) (j : Option TaskId) :
    (reply q a j).slots a.dst = some (answer j) ∧
    (∀ k, k ≠ a.dst → (reply q a j).slots k = a.residual k) ∧
    (∀ i t, ¬permits (worker a) (.worker i t)) ∧
    (∀ x, permits (reply q a j) x ↔ permits q x ∨ ∃ i, j = some i ∧ x = .worker i a.tag) := by
  refine ⟨if_pos rfl,fun _ ne => slot_frame _ _ ne,childHasNoWorker _,?_⟩
  intro x
  cases j with
  | none => simp [reply,permits,SharedCells.resume]
  | some i =>
    change rights {q.grants with workers := (i,a.tag)::q.grants.workers} x ↔ _
    simp only [permits,rights,List.mem_cons,Option.some.injEq]
    constructor
    · rintro (h | ⟨w,mem,eq⟩)
      · exact .inl (.inl h)
      · rcases mem with rfl | mem
        · exact .inr ⟨i,rfl,eq⟩
        · exact .inl (.inr ⟨w,mem,eq⟩)
    · rintro ((h | ⟨w,mem,eq⟩) | ⟨_,rfl,eq⟩)
      · exact .inl h
      · exact .inr ⟨w,.inr mem,eq⟩
      · exact .inr ⟨_,.inl rfl,eq⟩

theorem linear (q : Snapshot) (a : Request) (i : TaskId) :
    operand (reply q a (some i)).slots (.copy a.dst) = none ∧
    dropPlace (reply q a (some i)).slots ⟨a.dst,[]⟩ = none ∧
    operand (reply q a (some i)).slots (.move a.dst) =
      some (answer (some i),setSlot (reply q a (some i)).slots a.dst none) := by
  have atDst := (returned q a (some i)).1
  constructor
  · rw [operand,readSlot,atDst]; rfl
  constructor
  · unfold dropPlace readView view
    rw [atDst]
    rfl
  · rw [operand,readSlot,atDst]; rfl

variable [DecidableEq X] {machine : Tasks.Machine Snapshot X F}
  {r after : Tasks.Pool Snapshot X} {i t root : Nat} {spec : Tasks.Spec Snapshot X}

theorem transfer (machine : Tasks.Machine Snapshot X F) :
    Transfer permits machine q (issue q a) ↔ a.copies ⊆ q.grants.cells := by
  constructor
  · intro allowed h mem
    exact borrowed (allowed.2.1 h.ticket (.inl ⟨h,mem,rfl⟩))
  · intro allowed
    refine ⟨fun _ h => h,?_,fun j _ => ⟨?_,sharing _ _⟩⟩
    · rintro x (⟨h,mem,rfl⟩ | ⟨_,bad,_⟩)
      · exact .inl ⟨h,allowed mem,rfl⟩
      · contradiction
    · intro x h
      rcases ((returned q a (some j)).2.2.2 x).mp h with old | ⟨_,eq,eq'⟩
      · exact .inl old
      · cases eq; exact .inr eq'

theorem outcomes (machine : Tasks.Machine Snapshot X F) (r : Tasks.Pool Snapshot X)
    (i t : Nat) (q : Snapshot) (a : Request) (out : Tasks.State Snapshot X F) :
    Fire machine r i t (issue q a) out ↔
      out = .running (r.resume i t (reply q a none)) ∨
      out = .running (fork r i t (reply q a (some r.tasks.next)) a.tag (worker a)) := by
  constructor
  · intro ran
    cases ran
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact .spawnNo
    · exact .spawnYes

theorem preserved (ok : accepts q a = true)
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read i = some (.live t q))
    (ran : Fire machine r i t (issue q a) (.running after)) :
    Good permits after ∧ after.cells = r.cells ∧
    ((after.tasks.read i = some (.live t (reply q a none)) ∧
      after.tasks.next = r.tasks.next ∧ after.tasks.read r.tasks.next = none) ∨
     (after.tasks.read i = some (.live t (reply q a (some r.tasks.next))) ∧
      after.tasks.next = r.tasks.next + 1 ∧
      after.tasks.read r.tasks.next = some (.live a.tag (worker a)) ∧
      ∀ k, Holds permits after k (.worker r.tasks.next a.tag) ↔ k = i)) := by
  have allowed := (transfer (a := a) (q := q) machine).mpr (accepted.mp ok).2
  have ne := Nat.ne_of_lt (valid.tasks.2 _ _ live).1.2
  rcases (outcomes machine r i t q a _).mp ran with no | yes
  · cases no
    refine ⟨good.resume live allowed.1,rfl,.inl ⟨by simp [Pool.resume,Table.put],rfl,?_⟩⟩
    have empty : r.tasks.read r.tasks.next = none := by
      cases h : r.tasks.read r.tasks.next with
      | none => rfl
      | some x => exact False.elim (Nat.lt_irrefl _ (valid.tasks.2 _ _ h).1.2)
    simp [Pool.resume,Table.put,Ne.symm ne,empty]
  · cases yes
    have fresh : ∀ j, ¬permits q (.worker r.tasks.next j) := by
      intro j owns
      exact good.freshTask valid a.tag i _ ⟨t,q,live,owns⟩ rfl
    obtain ⟨new,separate⟩ := allowed.2.2 r.tasks.next fresh
    have sound := good.spawn valid live allowed.2.1 new separate
    have parent : (fork r i t (reply q a (some r.tasks.next)) a.tag (worker a)).tasks.read i =
        some (.live t (reply q a (some r.tasks.next))) := by
      simp [fork,Pool.resume,Table.push,Table.put,ne]
    refine ⟨sound,rfl,.inr ⟨parent,rfl,by simp [fork,Pool.resume,Table.push,Table.put],?_⟩⟩
    intro k
    have held : Holds permits (fork r i t (reply q a (some r.tasks.next)) a.tag (worker a))
        i (.worker r.tasks.next a.tag) :=
      ⟨_,_,parent,((returned q a (some r.tasks.next)).2.2.2 _).mpr (.inr ⟨_,rfl,rfl⟩)⟩
    exact ⟨fun h => sound.unique _ _ _ _ h held rfl trivial,by rintro rfl; exact held⟩

#print axioms transfer
#print axioms linear
#print axioms preserved
end Makoto.S1.HostSpawn
