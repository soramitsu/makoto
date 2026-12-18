import Std

/-!
Core 0.2 task semantics (03 §6.4 and 04 §9.9). Q is a task-local stack,
V the value carrier and F a fault identity. A dispatch observes only Q.
The store is shared and is read at the instant an action runs, never at
the instant its caller's frame was created. Tags index type refinements.

Scheduling is relational. Each transition selects one thread, one
allocation outcome and any admissible host response. A worker's return
can be consumed once, entry return discards the pool and a fault ends
the whole run. Waiting for a worker does not give the caller a value.

The safety theorem covers every finite prefix, including prefixes of
infinite runs. It does not assert progress, fairness or handle typing.
The separate progress lemma states the handle premise explicitly.
-/

namespace Makoto.S1.Tasks

variable {Q V F : Type}

abbrev TaskId := Nat
abbrev CellId := Nat
abbrev Tag := Nat
abbrev Oracle := Nat → Bool

def mainId : TaskId := 1

inductive Kind where
  | mutex
  | atomic

structure Cell (V : Type) where
  kind : Kind
  tag : Tag
  value : V

inductive Thread (Q V : Type) where
  | live (tag : Tag) (stack : Q)
  | done (tag : Tag) (value : V)

/-- Fresh identifiers start at one and are never recycled, even after reaping. -/
structure Table (α : Type) where
  next : Nat
  read : Nat → Option α

namespace Table

variable {α : Type}

def empty : Table α := ⟨1, fun _ => none⟩

def put (h : Table α) (i : Nat) (x : Option α) : Table α :=
  ⟨h.next, fun j => if j = i then x else h.read j⟩

def push (h : Table α) (x : α) : Table α :=
  ⟨h.next + 1, (h.put h.next (some x)).read⟩

def Valid (h : Table α) (p : Nat → α → Prop) : Prop :=
  1 ≤ h.next ∧ ∀ i x, h.read i = some x → (1 ≤ i ∧ i < h.next) ∧ p i x

variable {h : Table α} {p : Nat → α → Prop} {i : Nat} {x y : α}

theorem valid_empty (p : Nat → α → Prop) : (empty : Table α).Valid p := by
  simp [Valid, empty]

theorem Valid.replace (v : h.Valid p) (old : h.read i = some x) (new : p i y) :
    (h.put i (some y)).Valid p := by
  refine ⟨v.1, fun j z hz => ?_⟩
  by_cases same : j = i
  · subst j
    simp [put] at hz
    subst z
    exact ⟨(v.2 _ _ old).1, new⟩
  · exact v.2 _ _ (by simpa [put, same] using hz)

theorem Valid.erase (v : h.Valid p) (i : Nat) : (h.put i none).Valid p := by
  refine ⟨v.1, fun j z hz => ?_⟩
  by_cases same : j = i
  · simp [put, same] at hz
  · exact v.2 _ _ (by simpa [put, same] using hz)

theorem Valid.push (v : h.Valid p) (new : p h.next x) : (h.push x).Valid p := by
  refine ⟨Nat.le_add_left _ _, fun j z hz => ?_⟩
  by_cases same : j = h.next
  · simp [Table.push, put, same] at hz
    subst z
    subst j
    exact ⟨⟨v.1, Nat.lt_succ_self _⟩, new⟩
  · have h₀ := v.2 j z (by simpa [Table.push, put, same] using hz)
    exact ⟨⟨h₀.1.1, Nat.lt_succ_of_lt h₀.1.2⟩, h₀.2⟩

end Table

structure Pool (Q V : Type) where
  tasks : Table (Thread Q V)
  cells : Table (Cell V)

inductive State (Q V F : Type) where
  | running (pool : Pool Q V)
  | exit (value : V)
  | fault (id : F)

def initial (tag : Tag) (entry : Q) : State Q V F :=
  .running ⟨Table.empty.push (.live tag entry), Table.empty⟩

/-- `store` cannot return the previous value. CAS returns the prior value
    even if comparison fails. The per-type wrapping operation belongs to
    the integer semantics supplied by the machine. -/
inductive Atomic (Q V : Type) where
  | load (k : V → Q)
  | store (value : V) (next : Q)
  | swap (value : V) (k : V → Q)
  | compareExchange (expected value : V) (k : V → Q)
  | fetchAddWrap (delta : V) (k : V → Q)

def Atomic.commit [DecidableEq V] (wrap : V → V → V) (old : V) : Atomic Q V → Q × V
  | .load k => (k old, old)
  | .store x q => (q, x)
  | .swap x k => (k old, x)
  | .compareExchange e x k => (k old, if old = e then x else old)
  | .fetchAddWrap x k => (k old, wrap old x)

/-- The lock callee runs without a scheduler switch. Its only external
    choices are allocation replies. Success yields the updated referent
    and return value, in that order. -/
structure Lock (Q V F : Type) where
  body : V → Oracle → Except F (V × V) → Prop
  requires : V → Prop
  ensures : V → V → V → Prop
  resume : V → Q

inductive Action (Q V F : Type) where
  | next (stack : Q)
  | host (reply : V → Prop) (k : V → Q)
  | fault (id : F)
  | ret (value : V)
  | spawn (childTag : Tag) (child : Q) (k : Option TaskId → Q)
  | join (worker : TaskId) (resultTag : Tag) (k : V → Q)
  | newCell (c : Cell V) (k : CellId → Q)
  | intoInner (id : CellId) (kind : Kind) (cellTag : Tag) (k : V → Q)
  | withLock (id : CellId) (cellTag : Tag) (call : Lock Q V F)
  | atomic (id : CellId) (cellTag : Tag) (op : Atomic Q V)

structure Machine (Q V F : Type) where
  dispatch : Q → Action Q V F
  wrap : Tag → V → V → V

def Pool.resume (r : Pool Q V) (i : TaskId) (tag : Tag) (q : Q) : Pool Q V :=
  { r with tasks := r.tasks.put i (some (.live tag q)) }

def Pool.replaceCell (r : Pool Q V) (j : CellId) (c : Option (Cell V)) : Pool Q V :=
  { r with cells := r.cells.put j c }

/-- The firing rules use no logical contracts, invariants or proof search. -/
inductive Fire [DecidableEq V] (m : Machine Q V F) (r : Pool Q V) (i : TaskId) (tag : Tag) :
    Action Q V F → State Q V F → Prop where
  | next {q} : Fire m r i tag (.next q) (.running (r.resume i tag q))
  | host {reply k x} (ok : reply x) :
      Fire m r i tag (.host reply k) (.running (r.resume i tag (k x)))
  | fault {f} : Fire m r i tag (.fault f) (.fault f)
  | exit {v} (entry : i = mainId) : Fire m r i tag (.ret v) (.exit v)
  | finish {v} (worker : i ≠ mainId) :
      Fire m r i tag (.ret v) (.running { r with tasks := r.tasks.put i (some (.done tag v)) })
  | spawnNo {t child k} :
      Fire m r i tag (.spawn t child k) (.running (r.resume i tag (k none)))
  | spawnYes {t child k} :
      Fire m r i tag (.spawn t child k)
        (.running { r with tasks := (r.resume i tag (k (some r.tasks.next))).tasks.push (.live t child) })
  | join {j t k x} (done : r.tasks.read j = some (.done t x)) :
      Fire m r i tag (.join j t k)
        (.running { r with tasks := (r.resume i tag (k x)).tasks.put j none })
  | newCell {c k} :
      Fire m r i tag (.newCell c k)
        (.running { r.resume i tag (k r.cells.next) with cells := r.cells.push c })
  | intoInner {j kind t k x} (found : r.cells.read j = some ⟨kind, t, x⟩) :
      Fire m r i tag (.intoInner j kind t k)
        (.running ((r.resume i tag (k x)).replaceCell j none))
  | withLock {j t call old oracle after result}
      (found : r.cells.read j = some ⟨.mutex, t, old⟩)
      (ran : call.body old oracle (.ok (after, result))) :
      Fire m r i tag (.withLock j t call)
        (.running ((r.resume i tag (call.resume result)).replaceCell j (some ⟨.mutex, t, after⟩)))
  | lockFault {j t call old oracle f}
      (found : r.cells.read j = some ⟨.mutex, t, old⟩)
      (ran : call.body old oracle (.error f)) :
      Fire m r i tag (.withLock j t call) (.fault f)
  | atomic {j t op old} (found : r.cells.read j = some ⟨.atomic, t, old⟩) :
      Fire m r i tag (.atomic j t op)
        (.running ((r.resume i tag (op.commit (m.wrap t) old).1).replaceCell j
          (some ⟨.atomic, t, (op.commit (m.wrap t) old).2⟩)))

inductive Step [DecidableEq V] (m : Machine Q V F) : State Q V F → State Q V F → Prop where
  | schedule {r : Pool Q V} {i t q out} (active : r.tasks.read i = some (.live t q))
      (fire : Fire m r i t (m.dispatch q) out) : Step m (.running r) out

inductive Reachable [DecidableEq V] (m : Machine Q V F) (start : State Q V F) :
    State Q V F → Prop where
  | refl : Reachable m start start
  | step {before after} (prior : Reachable m start before) (move : Step m before after) :
      Reachable m start after

/-- A task frame has no parameter recording the current contents of a cell.
    In particular, dispatch must re-establish a lock precondition for every
    payload admitted by its refinement. -/
structure Spec (Q V : Type) where
  frame : Tag → Q → Prop
  result : Tag → V → Prop
  cell : Tag → V → Prop

def Atomic.goals (s : Spec Q V) (tag t : Tag) (wrap : V → V → V) : Atomic Q V → Prop
  | .load k => ∀ old, s.cell t old → s.frame tag (k old)
  | .store x q => s.cell t x ∧ s.frame tag q
  | .swap x k => s.cell t x ∧ ∀ old, s.cell t old → s.frame tag (k old)
  | .compareExchange e x k =>
      s.cell t e ∧ s.cell t x ∧ ∀ old, s.cell t old → s.frame tag (k old)
  | .fetchAddWrap delta k =>
      s.cell t delta ∧ (∀ old, s.cell t old → s.cell t (wrap old delta)) ∧
      ∀ old, s.cell t old → s.frame tag (k old)

structure Lock.Goals (s : Spec Q V) (tag t : Tag) (call : Lock Q V F) : Prop where
  pre : ∀ old, s.cell t old → call.requires old
  progress : ∀ old, s.cell t old → call.requires old → ∀ oracle,
    ∃ new result, call.body old oracle (.ok (new, result))
  callee : ∀ old, s.cell t old → call.requires old → ∀ oracle out,
    call.body old oracle out → ∃ new result, out = .ok (new, result) ∧
      s.cell t new ∧ call.ensures old new result
  post : ∀ old, s.cell t old → call.requires old →
    ∀ new result, s.cell t new → call.ensures old new result → s.frame tag (call.resume result)

/-- The child entry and both possible parent continuations are mandatory.
    Join may assume only the declared result predicate. The current store,
    child scheduling order and success of allocations are all unknown. -/
def Action.goals (m : Machine Q V F) (s : Spec Q V) (tag : Tag) : Action Q V F → Prop
  | .next q => s.frame tag q
  | .host reply k => ∀ x, reply x → s.frame tag (k x)
  | .fault _ => False
  | .ret x => s.result tag x
  | .spawn t child k =>
      s.frame t child ∧ s.frame tag (k none) ∧ ∀ j, s.frame tag (k (some j))
  | .join _ t k => ∀ x, s.result t x → s.frame tag (k x)
  | .newCell c k => s.cell c.tag c.value ∧ ∀ j, s.frame tag (k j)
  | .intoInner _ _ t k => ∀ x, s.cell t x → s.frame tag (k x)
  | .withLock _ t call => Lock.Goals s tag t call
  | .atomic _ t op => op.goals s tag t (m.wrap t)

def AllGoals (m : Machine Q V F) (s : Spec Q V) : Prop :=
  ∀ tag q, s.frame tag q → (m.dispatch q).goals m s tag

def Thread.valid (s : Spec Q V) (root : Tag) (i : TaskId) : Thread Q V → Prop
  | .live tag q => (i = mainId → tag = root) ∧ s.frame tag q
  | .done tag v => i ≠ mainId ∧ s.result tag v

structure Pool.Valid (s : Spec Q V) (root : Tag) (r : Pool Q V) : Prop where
  tasks : r.tasks.Valid (Thread.valid s root)
  cells : r.cells.Valid (fun _ c => s.cell c.tag c.value)

def State.valid (s : Spec Q V) (root : Tag) : State Q V F → Prop
  | .running r => r.Valid s root
  | .exit x => s.result root x
  | .fault _ => False

variable [DecidableEq V] {m : Machine Q V F} {s : Spec Q V} {root tag : Tag} {entry : Q}

/-- Safety and correctness on return for *every* scheduler and oracle. -/
def Correct (machine : Machine Q V F) (spec : Spec Q V) (tag : Tag) (q : Q) : Prop :=
  ∀ out, Reachable machine (initial tag q) out → out.valid spec tag

theorem Atomic.commit_valid {t : Tag} {wrap : V → V → V} {old : V} {op : Atomic Q V}
    (inv : s.cell t old) (g : op.goals s tag t wrap) :
    s.frame tag (op.commit wrap old).1 ∧ s.cell t (op.commit wrap old).2 := by
  cases op with
  | load k => exact ⟨g old inv, inv⟩
  | store x q => exact ⟨g.2, g.1⟩
  | swap x k => exact ⟨g.2 old inv, g.1⟩
  | compareExchange e x k =>
    refine ⟨g.2.2 old inv, ?_⟩
    change s.cell t (if old = e then x else old)
    split
    · exact g.2.1
    · exact inv
  | fetchAddWrap delta k => exact ⟨g.2.2 old inv, g.2.1 old inv⟩

theorem Fire.preserves {r : Pool Q V} {i : TaskId} {a : Action Q V F} {out : State Q V F}
    (fire : Fire m r i tag a out) (valid : r.Valid s root)
    (active : r.tasks.read i = some (.live tag entry)) (g : a.goals m s tag) :
    out.valid s root := by
  have caller := valid.tasks.2 _ _ active
  have resume : ∀ q, s.frame tag q → (r.resume i tag q).tasks.Valid (Thread.valid s root) :=
    fun _ h => valid.tasks.replace active ⟨caller.2.1, h⟩
  cases fire with
  | next => exact ⟨resume _ g, valid.cells⟩
  | host ok => exact ⟨resume _ (g _ ok), valid.cells⟩
  | fault => exact False.elim g
  | exit main =>
    change s.result root _
    rw [← caller.2.1 main]
    exact g
  | finish worker =>
    exact ⟨valid.tasks.replace active ⟨worker, g⟩, valid.cells⟩
  | spawnNo => exact ⟨resume _ g.2.1, valid.cells⟩
  | spawnYes =>
    have higher : mainId < r.tasks.next := Nat.lt_of_le_of_lt caller.1.1 caller.1.2
    exact ⟨(resume _ (g.2.2 _)).push ⟨fun eq => False.elim (Nat.ne_of_lt higher eq.symm), g.1⟩, valid.cells⟩
  | join done =>
    have result := (valid.tasks.2 _ _ done).2.2
    exact ⟨(resume _ (g _ result)).erase _, valid.cells⟩
  | newCell =>
    exact ⟨resume _ (g.2 _), valid.cells.push g.1⟩
  | intoInner found =>
    have inv := (valid.cells.2 _ _ found).2
    exact ⟨resume _ (g _ inv), valid.cells.erase _⟩
  | withLock found ran =>
    have inv := (valid.cells.2 _ _ found).2
    have pre := g.pre _ inv
    obtain ⟨new, result, eq, cell, post⟩ := g.callee _ inv pre _ _ ran
    cases eq
    exact ⟨resume _ (g.post _ inv pre _ _ cell post), valid.cells.replace found cell⟩
  | lockFault found ran =>
    have inv := (valid.cells.2 _ _ found).2
    obtain ⟨_, _, eq, _, _⟩ := g.callee _ inv (g.pre _ inv) _ _ ran
    contradiction
  | atomic found =>
    have inv := (valid.cells.2 _ _ found).2
    have ok := Atomic.commit_valid inv g
    exact ⟨resume _ ok.1, valid.cells.replace found ok.2⟩

theorem Step.preserves {before after : State Q V F}
    (step : Step m before after) (g : AllGoals m s) (valid : before.valid s root) :
    after.valid s root := by
  cases step with
  | schedule active fire =>
    apply fire.preserves valid active
    exact g _ _ (valid.tasks.2 _ _ active).2.2

theorem sound (h : AllGoals m s) (init : s.frame tag entry) : Correct m s tag entry := by
  intro out reach
  induction reach with
  | refl =>
    exact ⟨(Table.valid_empty _).push ⟨fun _ => rfl, init⟩, Table.valid_empty _⟩
  | step _ move ih => exact move.preserves h ih

theorem no_fault (h : AllGoals m s) (init : s.frame tag entry) (f : F) :
    ¬Reachable m (initial tag entry) (.fault f) :=
  fun r => sound h init _ r

/- Distinguish genuine blocking from a bad resource reference. A type and
   ownership proof must justify Handles at each selected action. -/
def Action.Handles (r : Pool Q V) : Action Q V F → Prop
  | .join j t _ =>
      (∃ q, r.tasks.read j = some (.live t q)) ∨ (∃ v, r.tasks.read j = some (.done t v))
  | .intoInner j kind t _ => ∃ v, r.cells.read j = some ⟨kind, t, v⟩
  | .withLock j t _ => ∃ v, r.cells.read j = some ⟨.mutex, t, v⟩
  | .atomic j t _ => ∃ v, r.cells.read j = some ⟨.atomic, t, v⟩
  | _ => True

def Action.Waiting (r : Pool Q V) : Action Q V F → Prop
  | .host reply _ => ¬∃ v, reply v
  | .join j t _ => ∃ q, r.tasks.read j = some (.live t q)
  | _ => False

/-- A diverging lock callee cannot complete an atomic step. This is
    ruled out independently of handle validity by the lock call rule. -/
def Action.Defined (r : Pool Q V) : Action Q V F → Prop
  | .withLock j t call =>
      ∃ old oracle out, r.cells.read j = some ⟨.mutex, t, old⟩ ∧ call.body old oracle out
  | _ => True

theorem fire_iff {r : Pool Q V} {i : TaskId} {a : Action Q V F} :
    (∃ out, Fire m r i tag a out) ↔ a.Handles r ∧ (¬a.Waiting r) ∧ a.Defined r := by
  constructor
  · rintro ⟨_, fire⟩
    cases fire with
    | host reply => exact ⟨trivial, fun blocked => blocked ⟨_, reply⟩, trivial⟩
    | join done =>
      refine ⟨Or.inr ⟨_, done⟩, ?_, trivial⟩
      rintro ⟨_, live⟩
      rw [done] at live
      cases live
    | intoInner found | atomic found => exact ⟨⟨_, found⟩, id, trivial⟩
    | withLock found ran | lockFault found ran =>
      exact ⟨⟨_, found⟩, id, ⟨_, _, _, found, ran⟩⟩
    | _ => exact ⟨trivial, id, trivial⟩
  · rintro ⟨typed, ready, defined⟩
    cases a with
    | next => exact ⟨_, .next⟩
    | host reply k =>
      obtain ⟨x, ok⟩ := Classical.byContradiction ready
      exact ⟨_, .host ok⟩
    | fault => exact ⟨_, .fault⟩
    | ret =>
      by_cases entryTask : i = mainId
      · exact ⟨_, .exit entryTask⟩
      · exact ⟨_, .finish entryTask⟩
    | spawn => exact ⟨_, .spawnNo⟩
    | join =>
      obtain ⟨_, done⟩ := Or.resolve_left typed ready
      exact ⟨_, .join done⟩
    | newCell => exact ⟨_, .newCell⟩
    | intoInner =>
      obtain ⟨_, found⟩ := typed
      exact ⟨_, .intoInner found⟩
    | withLock j t call =>
      obtain ⟨old, oracle, out, found, ran⟩ := defined
      cases out with
      | ok pair =>
        obtain ⟨_, _⟩ := pair
        exact ⟨_, .withLock found ran⟩
      | error f => exact ⟨_, .lockFault found ran⟩
    | atomic =>
      obtain ⟨_, found⟩ := typed
      exact ⟨_, .atomic found⟩

theorem progress {r : Pool Q V} {i : TaskId}
    (goals : AllGoals m s) (valid : r.Valid s root)
    (active : r.tasks.read i = some (.live tag entry))
    (typed : (m.dispatch entry).Handles r) (ready : ¬(m.dispatch entry).Waiting r) :
    ∃ out, Step m (.running r) out := by
  have defined : (m.dispatch entry).Defined r := by
    have g := goals _ _ (valid.tasks.2 _ _ active).2.2
    cases act : m.dispatch entry with
    | withLock j t call =>
      rw [act] at g typed
      obtain ⟨old, found⟩ := typed
      have inv := (valid.cells.2 _ _ found).2
      obtain ⟨_, _, run⟩ := g.progress old inv (g.pre old inv) (fun _ => false)
      exact ⟨_, _, _, found, run⟩
    | _ => trivial
  obtain ⟨out, runs⟩ := (fire_iff (m := m) (i := i) (tag := tag)).mpr ⟨typed, ready, defined⟩
  exact ⟨out, .schedule active runs⟩

theorem reaped {r : Pool Q V} {i j : TaskId} {t : Tag} {k : V → Q} {out : Pool Q V}
    (step : Fire m r i tag (.join j t k) (.running out)) : out.tasks.read j = none := by
  cases step
  simp [Table.put]

theorem Correct.exit {value : V} (ok : Correct m s tag entry)
    (reach : Reachable m (initial tag entry) (.exit value)) : s.result tag value :=
  ok _ reach

theorem Correct.worker {r : Pool Q V} {j : TaskId} {t : Tag} {v : V} (ok : Correct m s tag entry)
    (reach : Reachable m (initial tag entry) (.running r))
    (done : r.tasks.read j = some (.done t v)) : s.result t v :=
  ((ok _ reach).tasks.2 _ _ done).2.2

/-- A step of another task can change shared cells but cannot alter a live
    caller's local facts. This also covers a caller waiting in a join. -/
theorem Fire.frame {r after : Pool Q V} {i j : TaskId} {a : Action Q V F} {t : Tag} {q : Q}
    (fire : Fire m r i tag a (.running after)) (different : j ≠ i)
    (bound : j < r.tasks.next) (live : r.tasks.read j = some (.live t q)) :
    after.tasks.read j = some (.live t q) := by
  cases fire with
  | spawnYes =>
    simp [Pool.resume, Table.put, Table.push, Nat.ne_of_lt bound, different, live]
  | @join worker _ _ _ done =>
    have distinct : j ≠ worker := by
      intro eq
      rw [← eq, live] at done
      cases done
    simp [Pool.resume, Table.put, distinct, different, live]
  | _ => simp [Pool.resume, Pool.replaceCell, Table.put, different, live]

def State.hasEntry (root : Tag) : State Q V F → Prop
  | .running r => ∃ q, r.tasks.read mainId = some (.live root q)
  | _ => True

private theorem Fire.keeps_entry {r after : Pool Q V} {i : TaskId} {a : Action Q V F}
    (fire : Fire m r i tag a (.running after))
    (active : r.tasks.read i = some (.live tag entry))
    (main : ∃ q, r.tasks.read mainId = some (.live root q)) (valid : r.Valid s root) :
    ∃ q, after.tasks.read mainId = some (.live root q) := by
  obtain ⟨q, live⟩ := main
  have bound := (valid.tasks.2 _ _ live).1.2
  by_cases same : mainId = i
  · subst i
    have eq := (valid.tasks.2 _ _ active).2.1 rfl
    subst tag
    cases fire with
    | finish worker => exact False.elim (worker rfl)
    | @join j _ _ _ done =>
      have different : mainId ≠ j := by
        intro e
        rw [← e, live] at done
        cases done
      simp [Table.put, Pool.resume, different]
    | spawnYes => simp [Table.push, Table.put, Pool.resume, Nat.ne_of_lt bound]
    | _ => simp [Table.put, Pool.resume, Pool.replaceCell]
  · exact ⟨q, fire.frame same bound live⟩

theorem live_entry {out : State Q V F} (goals : AllGoals m s) (init : s.frame tag entry)
    (run : Reachable m (initial tag entry) out) : out.hasEntry tag := by
  induction run with
  | refl => exact ⟨_, rfl⟩
  | @step _ after prior step ih =>
    cases step with
    | schedule active fire =>
      cases after with
      | running => exact fire.keeps_entry active ih (sound goals init _ prior)
      | _ => trivial

/-- With valid handles, the only way a running program can stop taking
    steps is if every live task, including entry, has to wait. -/
theorem stalled {r : Pool Q V} (goals : AllGoals m s) (init : s.frame tag entry)
    (run : Reachable m (initial tag entry) (.running r))
    (typed : ∀ i t q, r.tasks.read i = some (.live t q) → (m.dispatch q).Handles r)
    (stuck : ¬∃ out, Step m (.running r) out) :
    (∃ q, r.tasks.read mainId = some (.live tag q)) ∧
      ∀ i t q, r.tasks.read i = some (.live t q) → (m.dispatch q).Waiting r := by
  refine ⟨live_entry goals init run, fun i t q active => ?_⟩
  apply Classical.byContradiction
  intro ready
  exact stuck (progress goals (sound goals init _ run) active (typed i t q active) ready)

section Controls

/- A worker returns seven. The parent consumes it or returns zero on
   spawn refusal. In the changed program refusal leads to fault 42. -/
private inductive Pc where
  | start
  | worker
  | join (j : Nat)
  | finish (v : Nat)
  | failed

private def demo (bad : Bool) : Machine Pc Nat Nat where
  wrap _ x y := (x + y) % 256
  dispatch
    | .start => .spawn 1 .worker (fun h =>
      match h with
      | none => if bad then .failed else .finish 0
      | some j => .join j)
    | .worker => .ret 7
    | .join j => .join j 1 .finish
    | .finish x => .ret x
    | .failed => .fault 42

private def rules : Spec Pc Nat where
  frame t q :=
    match q with
    | .start | .join _ => t = 0
    | .worker => t = 1
    | .finish v => t = 0 ∧ (v = 0 ∨ v = 7)
    | .failed => False
  result t x := if t = 0 then x = 0 ∨ x = 7 else x = 7
  cell _ x := x < 256

private theorem certified : Correct (demo false) rules 0 .start := by
  apply sound
  · intro t q ok
    cases q <;> simp_all [rules, demo, Action.goals]
  · rfl

private def fresh : Pool Pc Nat := ⟨Table.empty.push (.live 0 .start), Table.empty⟩

private def occupied : Pool Pc Nat :=
  { fresh with tasks := (fresh.resume 1 0 (.join 2)).tasks.push (.live 1 .worker) }

private def finished : Pool Pc Nat :=
  { occupied with tasks := occupied.tasks.put 2 (some (.done 1 7)) }

private def consumed : Pool Pc Nat :=
  { finished with tasks := (finished.resume 1 0 (.finish 7)).tasks.put 2 none }

private theorem launched : Reachable (demo false) (initial 0 .start) (.running occupied) :=
  .step .refl (.schedule (i := 1) (t := 0) (q := .start) rfl .spawnYes)

example : ¬∃ out, Fire (demo false) occupied 1 0 (.join 2 1 .finish) out :=
  fun h => (fire_iff.mp h).2.1 ⟨.worker, rfl⟩

example : Reachable (demo false) (initial 0 .start) (.exit 7) := by
  have w : Step (demo false) (.running occupied) (.running finished) :=
    .schedule (i := 2) (t := 1) (q := .worker) rfl (.finish (by decide))
  have j : Step (demo false) (.running finished) (.running consumed) :=
    .schedule (i := 1) (t := 0) (q := .join 2) rfl (.join (x := 7) rfl)
  exact .step (.step (.step launched w) j)
    (.schedule (i := 1) (t := 0) (q := .finish 7) rfl (.exit rfl))

example : ¬∃ out, Fire (demo false) consumed 1 0 (.join 2 1 .finish) out := by
  rintro h
  rcases (fire_iff.mp h).1 with ⟨_, live⟩ | ⟨_, done⟩
  · cases live
  · cases done

example : ¬AllGoals (demo true) rules := by
  intro h
  apply no_fault (tag := 0) (entry := Pc.start) h (by rfl) 42
  have failed : Reachable (demo true) (initial 0 .start)
      (.running (fresh.resume 1 0 .failed)) :=
    .step .refl (.schedule (i := 1) (t := 0) (q := .start) rfl .spawnNo)
  exact .step failed (.schedule (i := 1) (t := 0) (q := .failed) rfl .fault)

example : ¬Atomic.goals rules 0 0 ((demo false).wrap 0)
    (.compareExchange 7 256 (fun _ => .start)) :=
  fun h => Nat.lt_irrefl 256 h.2.1

example : Atomic.commit ((demo false).wrap 0) 7 (.compareExchange 8 9 Pc.finish) = (.finish 7, 7) :=
  rfl

private def altered : Lock Pc Nat Nat where
  body old choices out := out = if choices 0 then .ok (old, 0) else .error 42
  requires _ := True
  ensures old new result := old = new ∧ result = 0
  resume := .finish

example : ¬Lock.Goals rules 0 0 altered := by
  intro h
  obtain ⟨_, _, eq, _⟩ := h.callee 0 (by change 0 < 256; decide) trivial (fun _ => false) (.error 42) rfl
  cases eq

end Controls

end Makoto.S1.Tasks
