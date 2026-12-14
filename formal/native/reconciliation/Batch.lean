import Std

/-!
Composition of the NiuePay record_batch loop from finite local paths.
The instruction semantics, input decoding, memory separation and the link
to record_one are premises supplied by a concrete machine model. The
theorems below establish the unbounded induction over the remaining rows.
-/
namespace NiuePay.Batch

abbrev Word := BitVec 64

structure Lengths where
  kind : Word
  scheduled : Word
  collected : Word
  waived : Word
  count : Word
  assessedCount : Word
  assessedFee : Word
  flags : Word

def Lengths.valid (n : Lengths) : Prop :=
  n.kind.toNat ≤ 65535 ∧ n.scheduled = n.kind ∧ n.collected = n.kind ∧
  n.waived = n.kind ∧ n.count = n.kind ∧ n.assessedCount = n.kind ∧
  n.assessedFee = n.kind ∧ n.flags = n.kind

variable {State Row CPU : Type}

structure Outcome (State : Type) where
  totals : State
  accepted : Word
  code : Nat

/-- The two local facts used from the contract of record_one. -/
structure RowLaw (step : State → Row → State × Nat) : Prop where
  bounded : ∀ t r, (step t r).2 ≤ 6
  unchanged : ∀ t r, (step t r).2 ≠ 0 → (step t r).1 = t

/-- All and only the rows in this list committed, in input order. -/
inductive Accepted (step : State → Row → State × Nat) :
    State → List Row → State → Prop where
  | nil (s) : Accepted step s [] s
  | snoc {s t next done row} : Accepted step s done t →
      step t row = (next, 0) → Accepted step s (done ++ [row]) next

/-- A valid batch exhausts the input or stops at precisely its first refused row. -/
def Exact (step : State → Row → State × Nat) (initial : State)
    (rows : List Row) (out : Outcome State) : Prop :=
  ∃ done rest, rows = done ++ rest ∧ done.length = out.accepted.toNat ∧
    Accepted step initial done out.totals ∧
    match rest with
    | [] => out.code = 0
    | row :: _ => out.code ≠ 0 ∧ out.code ≤ 6 ∧
        step out.totals row = (out.totals, out.code)

/-- head relates the live index and accumulator to registers and spill slots.
At a return, observe reads the caller's totals and both outcome fields. -/
structure Machine (State CPU : Type) where
  next : CPU → Option CPU
  head : CPU → Word → State → Prop
  observe : CPU → Option (Outcome State)

def Machine.path (m : Machine State CPU) : CPU → CPU → Prop :=
  Relation.TransGen (fun a b => m.next a = some b)

def Machine.returns (m : Machine State CPU) (a : CPU) (out : Outcome State) : Prop :=
  ∃ b, m.path a b ∧ m.next b = none ∧ m.observe b = some out

variable {m : Machine State CPU} {step : State → Row → State × Nat}
  {initial : State} {rows : List Row} {n : Lengths} {start : CPU}

/-- Obligations at the entry and at a single reached loop head.
Every path is finite and nonempty. No row read is needed on bad shapes. -/
structure Paths (m : Machine State CPU) (step : State → Row → State × Nat)
    (initial : State) (rows : List Row) (n : Lengths) (start : CPU) : Prop where
  size : n.valid → rows.length = n.kind.toNat
  invalid : ¬n.valid → m.returns start ⟨initial, 0, 7⟩
  empty : n.valid → n.kind = 0 → m.returns start ⟨initial, 0, 0⟩
  first : n.valid → n.kind ≠ 0 → ∃ h, m.path start h ∧ m.head h 0 initial
  reject : ∀ {h i t row next code}, m.head h i t → i.toNat < n.kind.toNat →
    rows[i.toNat]? = some row → step t row = (next, code) → code ≠ 0 →
    m.returns h ⟨next, i, code⟩
  last : ∀ {h i t row next}, m.head h i t → i.toNat < n.kind.toNat →
    rows[i.toNat]? = some row → step t row = (next, 0) → i + 1 = n.kind →
    m.returns h ⟨next, n.kind, 0⟩
  back : ∀ {h i t row next}, m.head h i t → i.toNat < n.kind.toNat →
    rows[i.toNat]? = some row → step t row = (next, 0) → i + 1 ≠ n.kind →
    ∃ h', m.path h h' ∧ m.head h' (i + 1) next

theorem increment {i : Word} (shape : n.valid) (lt : i.toNat < n.kind.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  have bound := shape.1
  rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem chain {a b : CPU} {out : Outcome State}
    (path : m.path a b) (ret : m.returns b out) : m.returns a out := by
  obtain ⟨last, rest, halted, result⟩ := ret
  exact ⟨last, Relation.TransGen.trans path rest, halted, result⟩

private theorem loop (p : Paths m step initial rows n start)
    (law : RowLaw step) (shape : n.valid)
    (rest : List Row) (done : List Row) (h : CPU) (i : Word) (t : State)
    (split : rows = done ++ rest) (used : done.length = i.toNat)
    (accepted : Accepted step initial done t)
    (head : m.head h i t) (nonempty : rest ≠ []) :
    ∃ out, m.returns h out ∧ Exact step initial rows out := by
  induction rest generalizing done h i t with
  | nil => exact (nonempty rfl).elim
  | cons row tail ih =>
    have size := p.size shape
    have length : i.toNat + (tail.length + 1) = n.kind.toNat := by
      rw [split, List.length_append, List.length_cons, used] at size
      exact size
    have lt : i.toNat < n.kind.toNat := by omega
    have read : rows[i.toNat]? = some row := by
      rw [split, List.getElem?_append_right (Nat.le_of_eq used), ← used, Nat.sub_self]
      rfl
    obtain ⟨next, code, hs⟩ : ∃ next code, step t row = (next, code) :=
      ⟨(step t row).1, (step t row).2, rfl⟩
    by_cases ok : code = 0
    · subst code
      have index := increment shape lt
      have more : (done ++ [row]).length = (i + 1).toNat := by
        rw [index, List.length_append, used]; rfl
      have advanced := Accepted.snoc accepted hs
      by_cases last : i + 1 = n.kind
      · have full : tail = [] := by
          rw [last] at index
          apply List.length_eq_zero_iff.mp
          omega
        subst tail
        rw [last] at more
        exact ⟨_, p.last head lt read hs last, done ++ [row], [],
          by simpa using split, more, advanced, rfl⟩
      · have remains : tail ≠ [] := by
          intro empty
          apply last
          apply BitVec.eq_of_toNat_eq
          subst tail
          rw [index]; simpa using length
        obtain ⟨h', path, entered⟩ := p.back head lt read hs last
        obtain ⟨out, finish, exactPrefix⟩ :=
          ih (done ++ [row]) h' (i + 1) next (by simp [split]) more advanced entered remains
        exact ⟨out, chain path finish, exactPrefix⟩
    · have bound : code ≤ 6 := by simpa [hs] using law.bounded t row
      have same : next = t := by
        simpa [hs] using law.unchanged t row (by simpa [hs] using ok)
      subst next
      exact ⟨_, p.reject head lt read hs ok, done, row :: tail,
        split, used, accepted, ok, bound, hs⟩

/-- A finite run to a halt exists from the actual entry. The failure code
on invalid input is disjoint from every code returned by a valid batch. -/
theorem recordBatch (p : Paths m step initial rows n start) (law : RowLaw step) :
    ∃ out, m.returns start out ∧
      ((¬n.valid ∧ out = ⟨initial, 0, 7⟩) ∨
       (n.valid ∧ Exact step initial rows out)) := by
  by_cases shape : n.valid
  · by_cases zero : n.kind = 0
    · have empty : rows = [] := List.length_eq_zero_iff.mp (by simpa [zero] using p.size shape)
      exact ⟨_, p.empty shape zero, .inr ⟨shape, [], [], empty, rfl, .nil initial, rfl⟩⟩
    · obtain ⟨h, path, head⟩ := p.first shape zero
      have nonempty : rows ≠ [] := by
        intro e
        apply zero
        exact BitVec.eq_of_toNat_eq (by simpa [e] using (p.size shape).symm)
      obtain ⟨out, ret, exactPrefix⟩ :=
        loop p law shape rows [] h 0 initial rfl rfl (.nil initial) head nonempty
      exact ⟨out, chain path ret, .inr ⟨shape, exactPrefix⟩⟩
  · exact ⟨_, p.invalid shape, .inl ⟨shape, rfl⟩⟩

theorem Exact.bounds {out : Outcome State} (run : Exact step initial rows out) :
    out.code ≤ 6 ∧ out.accepted.toNat ≤ rows.length ∧
      (out.code = 0 ↔ out.accepted.toNat = rows.length) := by
  obtain ⟨done, rest, rfl, used, _, stop⟩ := run
  cases rest with
  | nil =>
    change out.code = 0 at stop
    simp [stop, used]
  | cons row tail =>
    exact ⟨stop.2.1, by simp [used], by simp [stop.1, used]⟩

/-- Instantiate once for each count or wide total. Lawful successful
updates add the corresponding contribution. Refused rows add nothing. -/
theorem Exact.projection {out : Outcome State} (run : Exact step initial rows out)
    (read : State → Nat) (weight : Row → Nat)
    (commit : ∀ t row next, step t row = (next, 0) → read next = read t + weight row) :
    read out.totals = read initial + ((rows.take out.accepted.toNat).map weight).sum := by
  obtain ⟨done, rest, rfl, used, accepted, _⟩ := run
  rw [← used, List.take_left]
  suffices ∀ {a b : State} {xs : List Row}, Accepted step a xs b →
      read b = read a + (xs.map weight).sum from this accepted
  intro a b xs ok
  induction ok with
  | nil => simp
  | snoc _ update ih => simp [commit _ _ _ update, ih, Nat.add_assoc]

inductive Exit (State : Type) where
  | ret (out : Outcome State)
  | more (index : Word) (totals : State)

instance (n : Lengths) : Decidable n.valid := by
  unfold Lengths.valid
  infer_instance

def referenceEntry (n : Lengths) (initial : State) : Exit State :=
  if n.valid then
    if n.kind = 0 then .ret ⟨initial, 0, 0⟩ else .more 0 initial
  else .ret ⟨initial, 0, 7⟩

def referenceIteration (step : State → Row → State × Nat) (n : Lengths)
    (i : Word) (t : State) (row : Row) : Exit State :=
  let result := step t row
  if result.2 = 0 then
    if i + 1 = n.kind then .ret ⟨result.1, n.kind, 0⟩
    else .more (i + 1) result.1
  else .ret ⟨result.1, i, result.2⟩

/-- An instruction lift can also describe just the branches between entry,
loop heads and return. A missing row gets stuck without a returned outcome. -/
inductive Phase (State : Type) where
  | entry
  | head (index : Word) (totals : State)
  | returned (out : Outcome State)

def Exit.phase : Exit State → Phase State
  | .ret out => .returned out
  | .more i t => .head i t

def batchMachine (entry : Exit State) (iteration : Word → State → Row → Exit State)
    (rows : List Row) : Machine State (Phase State) where
  next
    | .entry => some entry.phase
    | .head i t => rows[i.toNat]?.map fun row => (iteration i t row).phase
    | .returned _ => none
  head h i t := h = .head i t
  observe
    | .returned out => some out
    | _ => none

variable {entry : Exit State} {iteration : Word → State → Row → Exit State}

private theorem finish {a : Phase State} {out : Outcome State}
    (next : (batchMachine entry iteration rows).next a = some (.returned out)) :
    (batchMachine entry iteration rows).returns a out :=
  ⟨.returned out, Relation.TransGen.single next, rfl, rfl⟩

theorem batchPaths (entry : Exit State) (iteration : Word → State → Row → Exit State)
    (he : entry = referenceEntry n initial)
    (hi : ∀ i t row, i.toNat < n.kind.toNat → rows[i.toNat]? = some row →
      iteration i t row = referenceIteration step n i t row)
    (size : n.valid → rows.length = n.kind.toNat) :
    Paths (batchMachine entry iteration rows) step initial rows n .entry where
  size := size
  invalid bad := by
    apply finish
    simp [batchMachine, he, referenceEntry, bad, Exit.phase]
  empty valid zero := by
    apply finish
    simp [batchMachine, he, referenceEntry, valid, zero, Exit.phase]
  first valid nonzero := by
    refine ⟨.head 0 initial, Relation.TransGen.single ?_, rfl⟩
    simp only [batchMachine, he, referenceEntry, if_pos valid, if_neg nonzero, Exit.phase]
  reject {h i t row next code} head lt read update err := by
    change h = .head i t at head
    subst h
    apply finish
    simp [batchMachine, read, hi i t row lt read, referenceIteration, update, err, Exit.phase]
  last {h i t row next} head lt read update endOfInput := by
    change h = .head i t at head
    subst h
    apply finish
    simp only [batchMachine, read, Option.map_some, hi i t row lt read,
      referenceIteration, update, if_true, if_pos endOfInput, Exit.phase]
  back {h i t row next} head lt read update more := by
    change h = .head i t at head
    subst h
    refine ⟨.head (i + 1) next, Relation.TransGen.single ?_, rfl⟩
    simp only [batchMachine, read, Option.map_some, hi i t row lt read,
      referenceIteration, update, if_true, if_neg more, Exit.phase]

/-- Two local equalities suffice to lift the branch expressions to a terminating
batch run. The iteration equation is needed only at valid row positions. -/
theorem recordBatchPure (entry : Exit State) (iteration : Word → State → Row → Exit State)
    (he : entry = referenceEntry n initial)
    (hi : ∀ i t row, i.toNat < n.kind.toNat → rows[i.toNat]? = some row →
      iteration i t row = referenceIteration step n i t row)
    (law : RowLaw step) (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, (batchMachine entry iteration rows).returns .entry out ∧
      ((¬n.valid ∧ out = ⟨initial, 0, 7⟩) ∨
       (n.valid ∧ Exact step initial rows out)) :=
  recordBatch (batchPaths entry iteration he hi size) law

#print axioms recordBatchPure
private theorem afterStep {a b c : CPU} (ab : m.next a = some b) (ac : m.path a c) :
    b = c ∨ m.path b c := by
  induction ac with
  | single ac => exact .inl (Option.some.inj (ab.symm.trans ac))
  | tail ax xc ih =>
    rcases ih with rfl | bx
    · exact .inr (.single xc)
    · exact .inr (.tail bx xc)

/-- Every terminating run from this entry observes the same result. -/
theorem Machine.returns.unique {a : CPU} {x y : Outcome State}
    (left : m.returns a x) (right : m.returns a y) : x = y := by
  obtain ⟨b, ab, stopB, readB⟩ := left
  obtain ⟨c, ac, stopC, readC⟩ := right
  have remaining : b = c ∨ m.path b c := by
    clear stopB readB
    induction ab with
    | single ab => exact afterStep ab ac
    | tail _ step ih =>
      rcases ih with rfl | suffix
      · cases stopC.symm.trans step
      · exact afterStep step suffix
  rcases remaining with rfl | bc
  · exact Option.some.inj (readB.symm.trans readC)
  · have running : m.next b ≠ none := by
      clear stopC readC ac
      induction bc with
      | single first => intro h; cases h.symm.trans first
      | tail _ _ ih => exact ih
    exact (running stopB).elim

/-- Lift a record_one validation predicate to the entire accepted prefix. -/
theorem Exact.every {out : Outcome State} (run : Exact step initial rows out)
    (ok : Row → Prop) (validated : ∀ t row next, step t row = (next, 0) → ok row) :
    ∀ row ∈ rows.take out.accepted.toNat, ok row := by
  obtain ⟨done, rest, rfl, used, accepted, _⟩ := run
  rw [← used, List.take_left]
  suffices ∀ {a b : State} {xs : List Row}, Accepted step a xs b →
      ∀ row ∈ xs, ok row from this accepted
  intro a b xs commits
  induction commits with
  | nil => simp
  | snoc _ update ih =>
    intro row mem
    rcases List.mem_append.mp mem with prev | last
    · exact ih row prev
    · rw [List.mem_singleton.mp last]
      exact validated _ _ _ update

#print axioms Machine.returns.unique
#print axioms Exact.every
#print axioms recordBatch
#print axioms Exact.bounds
#print axioms Exact.projection

end NiuePay.Batch
