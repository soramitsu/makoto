import LocalPredicate

/-!
Evaluate the caller's condition with a record for each reached atom.
A failed comparison never emits a successful trace. The repeated
empty test preserves the result but changes the number of events.
-/
namespace NativeProof.LocalEvaluation
open LocalPredicate (Test Expr guardExpr)
open LocalLookup (Candidate comparison breaks scan)
open LocalCaller (Observation lookup plan selected)
open TableReplay (Input inputs)
open GetAllocation (Bytes)
open SearchRead (Chain)

-- Candidate index, test site, stored length, query length, truth bit.
abbrev Event := Nat × Nat × Nat × Nat × Nat
abbrev Rows := List (List Event)
abbrev Result := Option (Bool × List Event)

def label (i n w c : Nat) : Test → Event
  | .lengths => (i, 1, n, w, if n = w then 1 else 0)
  | .empty => (i, 2, n, w, if n = 0 then 1 else 0)
  | .compare => (i, 3, n, w, if c = 2 then 1 else 0)

def recordTest (i site n w : Nat) (value : Bool) : Result :=
  some (value, [(i, site, n, w, if value then 1 else 0)])

def run (i n w c : Nat) : Expr → Result
  | .atom .lengths => recordTest i 1 n w (n == w)
  | .atom .empty => recordTest i 2 n w (n == 0)
  | .atom .compare =>
    if n = w ∧ n ≠ 0 ∧ (c = 1 ∨ c = 2) then recordTest i 3 n w (c == 2) else none
  | .both a b => do
    let (v, xs) ← run i n w c a
    if !v then return (false, xs)
    let (u, ys) ← run i n w c b
    return (u, xs ++ ys)
  | .either a b => do
    let (v, xs) ← run i n w c a
    if v then return (true, xs)
    let (u, ys) ← run i n w c b
    return (u, xs ++ ys)

-- For every expression, adding the labels preserves both failure
-- and the Boolean answer and gives exactly the evaluated test order.
theorem faithful (i n w c : Nat) (e : Expr) :
    run i n w c e = (LocalPredicate.eval n w c e).map
      (fun p => (p.1, p.2.map (label i n w c))) := by
  induction e with
  | atom t =>
    cases t <;> simp [run, LocalPredicate.eval, recordTest, label]
  | both a b ih jh | either a b ih jh =>
    cases left : LocalPredicate.eval n w c a with
    | none => simp [run, LocalPredicate.eval, ih, left]
    | some p =>
      obtain ⟨v,xs⟩ := p
      cases right : LocalPredicate.eval n w c b with
      | none => cases v <;> simp [run, LocalPredicate.eval, ih, jh, left, right]
      | some p =>
        obtain ⟨u,ys⟩ := p
        cases v <;> simp [run, LocalPredicate.eval, ih, jh, left, right]

def probe (w : Nat) (p : Candidate) : List Event :=
  let (i,a,c) := p
  (LocalPredicate.path a.length w).map (label i a.length w c)

def walk (e : Expr) (k : Bytes) (i : Nat) : Chain → Option (Nat × List Event)
  | [] => some (i, [])
  | (a,_) :: xs => do
    let (hit, tests) ← run i a.length k.length (comparison a k) e
    if hit then return (i, tests)
    let (stop, rest) ← walk e k (i+1) xs
    return (stop, tests ++ rest)

theorem traced (k : Bytes) (xs : Chain) (i : Nat) :
    walk guardExpr k i xs = some ((scan k i xs).1, (scan k i xs).2.flatMap (probe k.length)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,v⟩ := p
    have legal : LocalLookup.legal a.length k.length (comparison a k) = true := by
      unfold LocalLookup.legal comparison
      split
      · rfl
      · split <;> rfl
    have step := faithful i a.length k.length (comparison a k) guardExpr
    rw [LocalPredicate.shortCircuit legal] at step
    cases b : breaks a.length k.length (comparison a k) <;>
      simp [walk, step, b, ih, scan, probe]

private theorem width (k : Bytes) (h : Nat) : (LocalLookup.hashLoop h k).2.length = k.length := by
  induction k generalizing h with
  | nil => rfl
  | cons b k ih => simp [LocalLookup.hashLoop, ih]

def row (o : Observation) : List Event := o.probes.flatMap (probe o.steps.length)

theorem before (t : HistoryTable.TableState) (i : Input) :
    let xs := t.buckets (selected i)
    let o := lookup t i
    walk guardExpr i.key 0 xs = some (o.stop, row o) ∧
    o.stop = (SearchRead.find xs i.key).getD xs.length ∧ o.index = SearchRead.find xs i.key := by
  refine ⟨?_, LocalLookup.stopped _ _, (LocalCaller.position t i).1.trans (LocalLookup.located _ _)⟩
  unfold row
  have size : (lookup t i).steps.length = i.key.length := width i.key 0
  rw [size]
  exact traced i.key _ 0

def check (rows : Rows) : Bool := decide (rows = plan.map row)

def Verified (rows : Rows) : Prop :=
  rows.length = 35 ∧ ∀ (n : Nat), n < 35 →
    ∃ t i o r, LocalLookupPlan.states[n]? = some t ∧ inputs[n]? = some i ∧
      plan[n]? = some o ∧ o = lookup t i ∧ rows[n]? = some r ∧
      walk guardExpr i.key 0 (t.buckets (selected i)) = some (o.stop, r) ∧
      o.index = SearchRead.find (t.buckets (selected i)) i.key ∧ o.stop = o.index.getD o.len

theorem verify {rows : Rows} (ok : check rows = true) : Verified rows := by
  have eq : rows = plan.map row := of_decide_eq_true ok
  subst rows
  refine ⟨by rw [List.length_map, LocalLookupPlan.counts.1], ?_⟩
  intro n h
  have size : inputs.length = 35 := by decide +kernel
  have valid : n < inputs.length := by rwa [size]
  have atInput := List.getElem?_eq_getElem valid
  obtain ⟨t, old, here⟩ := LocalLookupPlan.earlier atInput
  obtain ⟨walked,_,found⟩ := before t inputs[n]
  exact ⟨_,_,_,_,old,atInput,here,rfl,by rw [List.getElem?_map, here]; rfl,
    walked,found,(LocalCaller.position _ _).2⟩

def duplicate : Expr := .both (.atom .lengths)
  (.either (.atom .empty) (.either (.atom .empty) (.atom .compare)))

def repeatEmpty (es : List Event) := es.flatMap fun e =>
  if e.2.1 = 2 ∧ e.2.2.2.2 = 0 then [e,e] else [e]

theorem repeated (i n w c : Nat) :
    run i n w c duplicate = (run i n w c guardExpr).map (fun p => (p.1, repeatEmpty p.2)) := by
  by_cases len : n = w
  · subst w
    by_cases z : n = 0
    · subst n
      rfl
    · by_cases good : c = 1 ∨ c = 2 <;>
        simp [run, duplicate, guardExpr, recordTest, z, good, repeatEmpty]
  · simp [run, duplicate, guardExpr, recordTest, len, repeatEmpty]

-- The changed condition reaches the same candidates, including the
-- final one on a hit. It changes only the list of observed tests.
theorem repeatedWalk (k : Bytes) (xs : Chain) (i : Nat) :
    walk duplicate k i xs =
      (walk guardExpr k i xs).map (fun p => (p.1, repeatEmpty p.2)) := by
  induction xs generalizing i with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨a,v⟩ := p
    cases h : run i a.length k.length (comparison a k) guardExpr with
    | none => simp [walk, repeated, h]
    | some step =>
      obtain ⟨hit, tests⟩ := step
      cases rest : walk guardExpr k (i+1) xs with
      | none => cases hit <;> simp [walk, repeated, h, ih, rest]
      | some out =>
        obtain ⟨stop, tail⟩ := out
        cases hit <;> simp [walk, repeated, h, ih, rest, repeatEmpty]

def count (es : List Event) (site bit : Nat) :=
  es.countP fun e => e.2.1 == site && e.2.2.2.2 == bit

theorem coverage :
    let events := plan.flatMap row
    events.length = 134 ∧ count events 1 0 = 16 ∧ count events 1 1 = 40 ∧
    count events 2 0 = 38 ∧ count events 2 1 = 2 ∧
    count events 3 0 = 24 ∧ count events 3 1 = 14 := by decide +kernel

theorem controls :
    let changed := (plan.map row).map repeatEmpty
    changed.flatten.length = 172 ∧ check changed = false ∧
    changed.flatten.filter (fun e => e.2.1 == 3) =
      (plan.flatMap row).filter (fun e => e.2.1 == 3) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``faithful
  checkNativeProofAxioms ``traced
  checkNativeProofAxioms ``before
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``repeated
  checkNativeProofAxioms ``repeatedWalk
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``controls

end NativeProof.LocalEvaluation
