import LocalEvaluation

/-!
Recover the position of every predicate in the caller's lookup file.
An offset counts all earlier non-predicate records, even across calls.
The library comparison is recorded before the truth of its negation.
-/
namespace NativeProof.LocalPredicateOrder
open LocalEvaluation (Rows Event label)
open LocalLookup (Candidate)
open LocalCaller (Observation plan)

-- The ordinary records carry the letters Q, H, B, K, C and E.
inductive Tag where
  | query | hash | bucket | key | compare | exit
  deriving DecidableEq, Repr

-- One-based row, allocation tick and the five observed predicate operands.
abbrev Stamp := Nat × Nat × Event
abbrev Mark := Nat × Stamp

inductive Item where
  | ordinary (tag : Tag)
  | test (p : Stamp)
  deriving DecidableEq, Repr

def tags : List Item → List Tag
  | [] => []
  | .ordinary t :: xs => t :: tags xs
  | .test _ :: xs => tags xs

def positions (i : Nat) : List Item → List Mark
  | [] => []
  | .ordinary _ :: xs => positions (i+1) xs
  | .test p :: xs => (i,p) :: positions i xs

private theorem lower {xs : List Item} {m : Mark} {i : Nat} (h : m ∈ positions i xs) :
    i ≤ m.1 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | ordinary t => exact Nat.le_trans (Nat.le_succ i) (ih h)
    | test p =>
      rcases List.mem_cons.mp h with rfl | tail
      · exact Nat.le_refl _
      · exact ih tail

private theorem conflict {xs ys : List Item} {p : Stamp} {i : Nat}
    (bad : positions (i+1) xs = (i,p) :: positions i ys) : False := by
  have mem : (i,p) ∈ positions (i+1) xs := by rw [bad]; exact List.mem_cons_self
  exact Nat.not_succ_le_self i (lower mem)

-- Equal projected letters and equal timed offsets force the entire
-- projected order, including consecutive tests at a shared offset.
theorem unique {xs ys : List Item} {i : Nat} (same : tags xs = tags ys)
    (matched : positions i xs = positions i ys) : xs = ys := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => cases b <;> contradiction
  | cons a xs ih =>
    cases ys with
    | nil => cases a <;> contradiction
    | cons b ys =>
      cases a with
      | ordinary t =>
        cases b with
        | ordinary u =>
          obtain ⟨rfl,tail⟩ := List.cons.inj same
          rw [ih (i := i+1) tail matched]
        | test q => exact (conflict (xs := xs) (ys := ys) (p := q) (i := i) matched).elim
      | test p =>
        cases b with
        | ordinary u => exact (conflict (xs := ys) (ys := xs) (p := p) (i := i) matched.symm).elim
        | test q =>
          have eq : p = q := congrArg Prod.snd (List.cons.inj matched).1
          subst q
          rw [ih (i := i) (ys := ys) same (List.cons.inj matched).2]

def probe (row tick width : Nat) (p : Candidate) : List Item :=
  let (j,a,c) := p
  let test := fun t => Item.test (row,tick,label j a.length width c t)
  [.ordinary .key, test .lengths] ++
    if a.length = width then
      [test .empty] ++ (if a.length = 0 then [] else [.ordinary .compare, test .compare])
    else []

theorem candidate (row tick width i : Nat) (p : Candidate) :
    (positions i (probe row tick width p)).map Prod.snd =
      (LocalEvaluation.probe width p).map (fun e => (row,tick,e)) ∧
    tags (probe row tick width p) = .key ::
      (if p.2.1.length = width ∧ width ≠ 0 then [.compare] else []) := by
  obtain ⟨j,a,c⟩ := p
  by_cases same : a.length = width
  · subst width
    by_cases z : a.length = 0 <;>
      simp [probe, LocalEvaluation.probe, LocalPredicate.path, positions, tags, z]
  · simp [probe, LocalEvaluation.probe, LocalPredicate.path, positions, tags, same]

def line (row tick : Nat) (o : Observation) :=
  [Item.ordinary .query] ++ List.replicate o.steps.length (.ordinary .hash) ++
  [.ordinary .bucket] ++ o.probes.flatMap (probe row tick o.steps.length) ++ [.ordinary .exit]

def stream := (plan.zip LocalPlan.plan).zipIdx.flatMap fun ((o,r),i) => line (i+1) r.start o

def expected := positions 0 stream

def grouped (marks : List Mark) : Rows :=
  (List.range 35).map fun i =>
    marks.filterMap fun (_,r,_,e) => if r = i+1 then some e else none

theorem joined : grouped expected = plan.map LocalEvaluation.row := by decide +kernel

theorem coverage :
    stream.length = 379 ∧ expected.length = 134 ∧ (tags stream).length = 245 ∧
    (tags stream).count .query = 35 ∧ (tags stream).count .hash = 46 ∧
    (tags stream).count .bucket = 35 ∧ (tags stream).count .key = 56 ∧
    (tags stream).count .compare = 38 ∧ (tags stream).count .exit = 35 := by
  decide +kernel

-- Resolve the five predicate fields once before the row and timing fields.
local instance eventEq : DecidableEq Event := inferInstanceAs
  (DecidableEq (Nat × Nat × Nat × Nat × Nat))

def check (marks : List Mark) (rows : Rows) : Bool :=
  decide (marks = expected) && LocalEvaluation.check rows

structure Verified (marks : List Mark) (rows : Rows) : Prop where
  positions : marks = expected
  grouped : LocalPredicateOrder.grouped marks = rows
  evaluation : LocalEvaluation.Verified rows
  order : ∀ xs : List Item, tags xs = tags stream → LocalPredicateOrder.positions 0 xs = marks →
    xs = stream

theorem verify {marks : List Mark} {rows : Rows} (ok : check marks rows = true) :
    Verified marks rows := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨m,replay⟩ := ok
  have r : rows = plan.map LocalEvaluation.row := of_decide_eq_true replay
  exact ⟨m, by rw [m, r, joined], LocalEvaluation.verify replay,
    fun _ h k => unique h (k.trans m)⟩

-- Call 16: place the comparison result just before the C record that
-- supplies it. Both separate lists, including the ticks, stay unchanged.
def early := stream.take 135 ++ ((stream.drop 135).take 2).reverse ++ stream.drop 137

theorem controls :
    (stream.drop 135).take 2 =
      [.ordinary .compare, .test (16,1,0,3,1,1,1)] ∧
    tags early = tags stream ∧ (positions 0 early).map Prod.snd = expected.map Prod.snd ∧
    check (positions 0 early) (plan.map LocalEvaluation.row) = false := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``candidate
  checkNativeProofAxioms ``joined
  checkNativeProofAxioms ``coverage
  checkNativeProofAxioms ``verify
  checkNativeProofAxioms ``controls

end NativeProof.LocalPredicateOrder
