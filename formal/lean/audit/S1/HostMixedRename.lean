import Tasks

/-! Transport a task stack while retaining its task number, tag,
    host responses, result, lock body, shared cells and fault identity. -/
namespace Makoto.S1.Tasks.Transport
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {Q P V F : Type} {m : Machine Q V F} {d : Machine P V F}
    {r : Pool Q V} {i t : Nat} {q : Q} {src dst : State Q V F}
    {z : State P V F} {a : Action Q V F} {f : Q → P}


def thread (f : Q → P) : Thread Q V → Thread P V
  | .live tag q => .live tag (f q)
  | .done tag x => .done tag x

def jobs (f : Q → P) (s : Table (Thread Q V)) : Table (Thread P V) :=
  ⟨s.next, fun j => (s.read j).map (thread f)⟩

def pool (f : Q → P) (r : Pool Q V) : Pool P V := ⟨jobs f r.tasks,r.cells⟩

def state (f : Q → P) : State Q V F → State P V F
  | .running r => .running (pool f r)
  | .exit x => .exit x
  | .fault why => .fault why

def atomic (f : Q → P) : Atomic Q V → Atomic P V
  | .load k => .load (f ∘ k)
  | .store x q => .store x (f q)
  | .swap x k => .swap x (f ∘ k)
  | .compareExchange e x k => .compareExchange e x (f ∘ k)
  | .fetchAddWrap x k => .fetchAddWrap x (f ∘ k)

def action (f : Q → P) : Action Q V F → Action P V F
  | .next q => .next (f q)
  | .host reply k => .host reply (f ∘ k)
  | .fault why => .fault why
  | .ret x => .ret x
  | .spawn tag child k => .spawn tag (f child) (f ∘ k)
  | .join j tag k => .join j tag (f ∘ k)
  | .newCell c k => .newCell c (f ∘ k)
  | .intoInner j kind tag k => .intoInner j kind tag (f ∘ k)
  | .withLock j tag call =>
      .withLock j tag ⟨call.body,call.requires,call.ensures,f ∘ call.resume⟩
  | .atomic j tag op => .atomic j tag (atomic f op)

structure Agrees (f : Q → P) (m : Machine Q V F) (d : Machine P V F) : Prop where
  dispatch : ∀ q, d.dispatch (f q) = action f (m.dispatch q)
  wrap : d.wrap = m.wrap

theorem augment (f : Q → P) (s : Table (Thread Q V)) (i : Nat) (x : Option (Thread Q V)) :
    jobs f (s.put i x) = (jobs f s).put i (x.map (thread f)) := by
  simp only [jobs,Table.put]
  congr 1
  funext j
  split <;> rfl

theorem extendJobs (f : Q → P) (s : Table (Thread Q V)) (x : Thread Q V) :
    jobs f (s.push x) = (jobs f s).push (thread f x) := by
  simp only [Table.push]
  exact congrArg (fun a => Table.mk (s.next+1) a.read) (augment f s s.next (some x))

theorem live {w : P} : (pool f r).tasks.read i = some (.live t w) ↔
    ∃ q, r.tasks.read i = some (.live t q) ∧ f q = w := by
  simp only [pool,jobs,Option.map_eq_some_iff]
  constructor
  · rintro ⟨q,seen,eq⟩
    cases q <;> cases eq
    exact ⟨_,seen,rfl⟩
  rintro ⟨q,seen,rfl⟩
  exact ⟨_,seen,rfl⟩

theorem done {x : V} : (pool f r).tasks.read i = some (.done t x) ↔
    r.tasks.read i = some (.done t x) := by
  simp only [pool,jobs,Option.map_eq_some_iff]
  constructor
  · rintro ⟨q,seen,eq⟩
    cases q <;> cases eq
    exact seen
  exact fun seen => ⟨_,seen,rfl⟩

theorem commit [DecidableEq V] (f : Q → P) (op : Atomic Q V) (wrap : V → V → V) (x : V) :
    (atomic f op).commit wrap x = (f (op.commit wrap x).1,(op.commit wrap x).2) := by
  cases op <;> rfl

#print axioms augment
#print axioms extendJobs
#print axioms live
#print axioms done
#print axioms commit
end Makoto.S1.Tasks.Transport
