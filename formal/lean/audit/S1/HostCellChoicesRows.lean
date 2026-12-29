import HostCellChoices

/-! Inspect the complete task table, rather than restricting scheduler
    decisions to a sample of identifiers. Both relational firing and
    executable selection use the same per-task action. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Decision := Tasks.Selection.Choice Raw.Full.Value

/-- A real scheduler step with the chosen task id retained. -/
def Chosen (m : Mutex.Machine) (r : Table) (i : Nat) (out : State) :=
  ∃ t q, r.tasks.read i = some (.live t q) ∧ Tasks.Fire m r i t (m.dispatch q) out

def Solo (r : Table) (a : Start) :=
  (r.tasks.read 1 = some (.live 10 a)) ∧ ∀ i, i ≠ 1 → r.tasks.read i = none

structure Pair (r : Table) (a b : Start) : Prop where
  parent : r.tasks.read 1 = some (.live 10 a)
  worker : r.tasks.read 2 = some (.live 14 b)
  vacant : ∀ i, i ≠ 1 → i ≠ 2 → r.tasks.read i = none

/-- Exhaustive row for arbitrary answers, task ids and fork choices.
    A noncontinuing action is still classified by Fire. -/
structure Row (m : Mutex.Machine) (r : Table) (a : Act) (b : Option Act) : Prop where
  choices : ∀ i t, Chosen m r i t ↔
    (i = 1 ∧ Tasks.Fire m r 1 10 a t) ∨
    (i = 2 ∧ ∃ e, b = some e ∧ Tasks.Fire m r 2 14 e t)
  decisions : ∀ i (d : Decision), Tasks.Selection.select m r i d =
    if i = 1 then Tasks.Selection.next m r 1 10 d a
    else if i = 2 then b.bind (Tasks.Selection.next m r 2 14 d) else none

variable {m : Mutex.Machine} {s : Chain} {o : Heap.Oracle} {r : Table}
  {a b : Start} {x : Act} {y : Option Act} {t : State} {i : Nat}

private theorem fireAt {q : Start} {tag : Nat}
    (slot : r.tasks.read i = some (.live tag q)) (act : m.dispatch q = x) :
    Chosen m r i t ↔ Tasks.Fire m r i tag x t := by
  subst x
  constructor
  · rintro ⟨_,_,found,h⟩
    rw [slot] at found
    cases found
    exact h
  · exact fun h => ⟨tag,q,slot,h⟩

theorem Solo.row (h : Solo r a) (run : m.dispatch a = x) : Row m r x none := by
  constructor
  · intro id out
    by_cases eq : id = 1
    · subst id; simp [fireAt h.1 run]
    · simp [Chosen,h.2 id eq,eq]
  · intro id d
    by_cases eq : id = 1
    · subst id; simp [Tasks.Selection.select,h.1,run]
    · simp [Tasks.Selection.select,h.2 id eq,eq]

theorem Pair.row {v : Act} (h : Pair r a b) (left : m.dispatch a = x)
    (right : m.dispatch b = v) : Row m r x (some v) := by
  constructor
  · intro id out
    by_cases one : id = 1
    · subst id; simp [fireAt h.parent left]
    by_cases two : id = 2
    · subst id; simp [fireAt h.worker right]
    simp [Chosen,h.vacant id one two,one,two]
  · intro id d
    by_cases one : id = 1
    · subst id; simp [Tasks.Selection.select,h.parent,left]
    by_cases two : id = 2
    · subst id; simp [Tasks.Selection.select,h.worker,right]
    simp [Tasks.Selection.select,h.vacant id one two,one,two]

theorem Row.step (row : Row m r x y) :
    Tasks.Step m (.running r) t ↔
      Tasks.Fire m r 1 10 x t ∨ ∃ e, y = some e ∧ Tasks.Fire m r 2 14 e t := by
  constructor
  · intro h
    cases h with
    | schedule live fire =>
      rcases (row.choices _ _).mp ⟨_,_,live,fire⟩ with ⟨_,yes⟩ | ⟨_,yes⟩
      · exact .inl yes
      · exact .inr yes
  · intro h
    have event : ∃ i, Chosen m r i t := by
      cases h with
      | inl yes => exact ⟨1,(row.choices _ _).mpr (.inl ⟨rfl,yes⟩)⟩
      | inr yes => exact ⟨2,(row.choices _ _).mpr (.inr ⟨rfl,yes⟩)⟩
    obtain ⟨_,_,_,live,fire⟩ := event
    exact .schedule live fire

theorem Row.absent (row : Row m r x y) (ne : i ≠ 1) (empty : i ≠ 2 ∨ y = none) :
    (∀ t, ¬ Chosen m r i t) ∧ (∀ d, Tasks.Selection.select m r i d = none) := by
  constructor
  · intro t
    rcases empty with miss | no
    · simp [row.choices,ne,miss]
    · simp [row.choices,ne,no]
  · intro d
    rcases empty with miss | no
    · simp [row.decisions,ne,miss]
    · simp [row.decisions,ne,no]

theorem incomingOnly : Solo (incoming s o a) a := by
  refine ⟨rfl,fun i ne => ?_⟩
  simp [incoming,Chain.finished,Chain.post,Chain.resumed,Ticket.pool,issued,fresh,counterPool,
    CellStep.created,initial,Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push,Tasks.Table.empty,ne]

theorem Solo.resume (h : Solo r a) (q : Start) : Solo (r.resume 1 10 q) q := by
  refine ⟨rfl,fun i ne => ?_⟩
  simp [Tasks.Pool.resume,Tasks.Table.put,h.2 i ne,ne]

theorem Solo.fork (h : Solo r a) (next : r.tasks.next = 2) (z child : Start) :
    Pair (resultPool r z child true) (back z (some 2)) child := by
  simp only [resultPool,Tasks.Rights.fork,next]
  constructor
  · simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,next]
  · simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,next]
  · intro i left right
    simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,next,left,right,h.2 i left]

theorem Pair.left (h : Pair r a b) (q : Start) : Pair (r.resume 1 10 q) q b := by
  refine ⟨rfl,h.worker,fun i left right => ?_⟩
  simp [Tasks.Pool.resume,Tasks.Table.put,left,h.vacant i left right]

theorem Pair.right (h : Pair r a b) (q : Start) : Pair (r.resume 2 14 q) a q := by
  refine ⟨h.parent,rfl,fun i left right => ?_⟩
  simp [Tasks.Pool.resume,Tasks.Table.put,right,h.vacant i left right]

theorem forkStep {z child : Start} (row : Row m r (.spawn 14 child (back z)) none) :
    Tasks.Step m (.running r) t ↔
      t = .running (resultPool r z child false) ∨ t = .running (resultPool r z child true) := by
  rw [row.step]
  constructor
  · rintro (h|⟨e,no,_⟩)
    · cases h with
      | spawnNo => exact .inl rfl
      | spawnYes => exact .inr rfl
    · contradiction
  · rintro (rfl|rfl)
    · exact .inl .spawnNo
    · exact .inl .spawnYes

theorem onlyStep (row : Row m r (.next a) none) :
    Tasks.Step m (.running r) t ↔ t = .running (r.resume 1 10 a) := by
  rw [row.step]
  constructor
  · rintro (h|⟨e,no,_⟩)
    · cases h; rfl
    · contradiction
  · rintro rfl; exact .inl .next

theorem firstSteps (row : Row m r (.next a) (some (.next b))) :
    Tasks.Step m (.running r) t ↔
    t = .running (r.resume 1 10 a) ∨ t = .running (r.resume 2 14 b) := by
  rw [row.step]
  constructor
  · rintro (h|⟨e,eq,h⟩)
    · cases h; exact .inl rfl
    · cases eq; cases h; exact .inr rfl
  · rintro (rfl|rfl)
    · exact .inl .next
    · exact .inr ⟨_,rfl,.next⟩

theorem paused (row : Row m r (.fault .limit) y) :
    Tasks.Step m (.running r) t ↔ t = .fault .limit ∨
    ∃ e, y = some e ∧ Tasks.Fire m r 2 14 e t := by
  rw [row.step]
  apply or_congr_left
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .fault

theorem entered (row : Row m r (.next a) (some x)) :
    Tasks.Step m (.running r) t ↔ t = .running (r.resume 1 10 a) ∨
    Tasks.Fire m r 2 14 x t := by
  rw [row.step]
  constructor
  · rintro (h|⟨e,eq,h⟩)
    · cases h; exact .inl rfl
    · cases eq; exact .inr h
  · rintro (rfl|h)
    · exact .inl .next
    · exact .inr ⟨_,rfl,h⟩

theorem remaining (row : Row m r (.fault .limit) (some (.next b))) :
    Tasks.Step m (.running r) t ↔ t = .fault .limit ∨ t = .running (r.resume 2 14 b) := by
  rw [paused row]
  constructor
  · rintro (rfl|⟨e,eq,h⟩)
    · exact .inl rfl
    · cases eq; cases h; exact .inr rfl
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr ⟨_,rfl,.next⟩

#print axioms Row.step
#print axioms firstSteps
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
