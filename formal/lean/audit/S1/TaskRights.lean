import Tasks

/-!
Local handle transfer for the scheduler in Tasks. A right is a permission
of the entire suspended stack. Different stacks may share a cell if none
can destroy it. Worker handles are always exclusive. A stack may surrender
permissions at any transition, including a worker return. This version does
not transfer handles via a result value or a stored cell payload.
-/

namespace Makoto.S1.Tasks.Rights

variable {Q V F : Type}

inductive Key where
  | worker (i : TaskId)
  | cell (i : CellId)

inductive Ticket where
  | worker (i : TaskId) (tag : Tag)
  | cell (i : CellId) (kind : Kind) (tag : Tag) (take : Bool)

def Ticket.key : Ticket → Key
  | .worker i _ => .worker i
  | .cell i .. => .cell i

def Ticket.exclusive : Ticket → Prop
  | .worker .. => True
  | .cell _ _ _ take => take = true

def Present (r : Pool Q V) : Ticket → Prop
  | .worker j t =>
      j ≠ mainId ∧ ((∃ q, r.tasks.read j = some (.live t q)) ∨
                      ∃ v, r.tasks.read j = some (.done t v))
  | .cell j k t _ => ∃ v, r.cells.read j = some ⟨k,t,v⟩

abbrev RightsOf (Q : Type) := Q → Ticket → Prop

def Holds (R : RightsOf Q) (r : Pool Q V) (i : TaskId) (x : Ticket) : Prop :=
  ∃ t q, r.tasks.read i = some (.live t q) ∧ R q x

/-- A ranking may change when an old worker handle moves into a new
    child. No global order on identifiers is imposed by the local rules. -/
def Ranked (R : RightsOf Q) (r : Pool Q V) (rank : TaskId → Nat) :=
  ∀ i j t, Holds R r i (.worker j t) → rank i < rank j

structure Good (R : RightsOf Q) (r : Pool Q V) : Prop where
  present : ∀ i x, Holds R r i x → Present r x
  unique : ∀ i j x y, Holds R r i x → Holds R r j y → x.key = y.key → x.exclusive → i = j
  order : ∃ rank, Ranked R r rank

def Keep (R : RightsOf Q) (q dest : Q) := ∀ x, R dest x → R q x

def Remove (R : RightsOf Q) (q dest : Q) (gone : Key) :=
  ∀ x, R dest x → R q x ∧ x.key ≠ gone

def Add (R : RightsOf Q) (q dest : Q) (fresh : Ticket) :=
  ∀ x, R dest x → R q x ∨ x = fresh

def Apart (R : RightsOf Q) (p child : Q) :=
  ∀ x y, R p x → R child y → x.key = y.key → ¬x.exclusive ∧ ¬y.exclusive

/-- The action rules inspect one local stack and its continuations.
    The successful spawn rule permits moving older worker handles into
    the child, even though its own identifier is greater than theirs. -/
def Transfer [DecidableEq V] (R : RightsOf Q) (m : Machine Q V F) (q : Q) :
    Action Q V F → Prop
  | .next q' => Keep R q q'
  | .host reply k => ∀ x, reply x → Keep R q (k x)
  | .ret _ | .fault _ => True
  | .spawn t child k =>
      Keep R q (k none) ∧ Keep R q child ∧
      ∀ j, (∀ tag, ¬R q (.worker j tag)) →
        Add R q (k (some j)) (.worker j t) ∧ Apart R (k (some j)) child
  | .join j t k => R q (.worker j t) ∧ ∀ v, Remove R q (k v) (.worker j)
  | .newCell c k => ∀ j, ∃ b, Add R q (k j) (.cell j c.kind c.tag b)
  | .intoInner j kind t k =>
      R q (.cell j kind t true) ∧ ∀ v, Remove R q (k v) (.cell j)
  | .withLock j t call =>
      (∃ b, R q (.cell j .mutex t b)) ∧ ∀ v, Keep R q (call.resume v)
  | .atomic j t op =>
      (∃ b, R q (.cell j .atomic t b)) ∧
      ∀ v, Keep R q (op.commit (m.wrap t) v).1

def Policy [DecidableEq V] (R : RightsOf Q) (m : Machine Q V F) (s : Spec Q V) :=
  ∀ tag q, s.frame tag q → Transfer R m q (m.dispatch q)

variable {R : RightsOf Q} {r after : Pool Q V} {i j : TaskId} {q dest : Q}
  {t root : Tag} {x : Ticket} {s : Spec Q V}

theorem Holds.at_live (held : Holds R r i x) (active : r.tasks.read i = some (.live t q)) :
    R q x := by
  obtain ⟨_,_,read,permission⟩ := held
  rw [active] at read
  cases read
  exact permission

theorem Present.bound (h : Present r x) (v : r.Valid s root) :
    match x.key with
    | .worker k => k < r.tasks.next
    | .cell k => k < r.cells.next := by
  cases x with
  | worker =>
    rcases h.2 with ⟨_,read⟩ | ⟨_,read⟩ <;> exact (v.tasks.2 _ _ read).1.2
  | cell =>
    obtain ⟨_,read⟩ := h
    exact (v.cells.2 _ _ read).1.2

theorem Present.resume (h : Present r x) (active : r.tasks.read i = some (.live t q)) (q' : Q) :
    Present (r.resume i t q') x := by
  cases x with
  | cell => exact h
  | worker k tag =>
    refine ⟨h.1,?_⟩
    by_cases eq : k = i
    · subst k
      rcases h.2 with ⟨_,read⟩ | ⟨_,read⟩ <;> rw [active] at read <;> cases read
      exact .inl ⟨q',by simp [Pool.resume,Table.put]⟩
    · simpa [Pool.resume,Table.put,eq] using h.2

/-- If a ticket is new, its identity is absent from every old stack. -/
def Fresh (R : RightsOf Q) (r : Pool Q V) (x : Ticket) :=
  ∀ i y, Holds R r i y → x.key ≠ y.key

theorem Good.freshTask (g : Good R r) (v : r.Valid s root) (tag : Tag) :
    Fresh R r (.worker r.tasks.next tag) := by
  intro k y held eq
  have bound := (g.present _ _ held).bound v
  rw [← eq] at bound
  exact Nat.lt_irrefl _ bound

theorem Good.freshCell (g : Good R r) (v : r.Valid s root) (kind : Kind) (tag : Tag) (b : Bool) :
    Fresh R r (.cell r.cells.next kind tag b) := by
  intro k y held eq
  have bound := (g.present _ _ held).bound v
  rw [← eq] at bound
  exact Nat.lt_irrefl _ bound

/-- Provenance includes a source map for moving rights at a fork. Only
    one stack can be the owner of newly allocated rights. -/
theorem Good.transfer (g : Good R r) (owner : TaskId) (src : TaskId → TaskId)
    (origin : ∀ k z, Holds R after k z →
      Holds R r (src k) z ∨ (k = owner ∧ Fresh R r z))
    (split : ∀ k l a b, Holds R after k a → Holds R after l b →
      a.key = b.key → a.exclusive → src k = src l → k = l)
    (order : ∃ rank, Ranked R after rank)
    (present : ∀ k z, Holds R after k z → Present after z) :
    Good R after := by
  refine ⟨present,?_,order⟩
  intro k l a b left right eq ex
  rcases origin _ _ left with old | ⟨same,fresh⟩
  · rcases origin _ _ right with other | ⟨_,fresh⟩
    · exact split _ _ _ _ left right eq ex (g.unique _ _ _ _ old other eq ex)
    · exact False.elim (fresh _ _ old eq.symm)
  · rcases origin _ _ right with other | ⟨same',_⟩
    · exact False.elim (fresh _ _ other eq)
    · exact same.trans same'.symm

theorem Good.restrict (g : Good R r)
    (sub : ∀ k z, Holds R after k z → Holds R r k z)
    (present : ∀ k z, Holds R after k z → Present after z) :
    Good R after := by
  obtain ⟨rank,order⟩ := g.order
  exact ⟨present, fun _ _ _ _ a b => g.unique _ _ _ _ (sub _ _ a) (sub _ _ b),
    rank, fun _ _ _ h => order _ _ _ (sub _ _ h)⟩

theorem Holds.resume (held : Holds R (r.resume i t dest) j x) :
    (j = i ∧ R dest x) ∨ (j ≠ i ∧ Holds R r j x) := by
  by_cases eq : j = i
  · subst j
    exact .inl ⟨rfl,held.at_live (t := t) (by simp [Pool.resume,Table.put])⟩
  · exact .inr ⟨eq,by simpa [Holds,Pool.resume,Table.put,eq] using held⟩

theorem Holds.keep (held : Holds R (r.resume i t dest) j x)
    (active : r.tasks.read i = some (.live t q)) (stay : Keep R q dest) :
    Holds R r j x := by
  rcases held.resume with ⟨rfl,h⟩ | ⟨_,h⟩
  · exact ⟨_,_,active,stay _ h⟩
  · exact h

theorem Good.resume (g : Good R r) (active : r.tasks.read i = some (.live t q))
    (stay : Keep R q dest) : Good R (r.resume i t dest) :=
  g.restrict (fun _ _ h => h.keep active stay)
    (fun _ _ h => (g.present _ _ (h.keep active stay)).resume active dest)

/-- Erasing an exclusive object removes its identity from the entire
    pool of live stacks, including all other suspended callers. -/
theorem Good.consume (g : Good R r) (active : r.tasks.read i = some (.live t q))
    (haveIt : R q x) (ex : x.exclusive) (remove : Remove R q dest x.key) :
    Good R (r.resume i t dest) ∧
    ∀ k y, Holds R (r.resume i t dest) k y → y.key ≠ x.key := by
  have stay : Keep R q dest := fun a h => (remove a h).1
  refine ⟨g.resume active stay,?_⟩
  intro k y held eq
  have owner : i = k :=
    g.unique _ _ _ _ ⟨_,_,active,haveIt⟩ (held.keep active stay) eq.symm ex
  subst k
  exact (remove _ (held.at_live (t := t) (by simp [Pool.resume,Table.put]))).2 eq

end Makoto.S1.Tasks.Rights
