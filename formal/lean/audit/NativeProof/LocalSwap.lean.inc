import LocalTimeline

/-!
A guard or bounds test can cross a transfer, header or release
without changing either projected stream. Keep the ordinal of each
possible edit, including those that preserve every clock reading.
-/
namespace NativeProof.LocalSwap
open LocalTimeline (Event Mark Line schedule outer project probe)

def isOuter (m : Mark) : Bool :=
  match m.2 with
  | .outer .. => true
  | _ => false

def decision (m : Mark) : Bool :=
  match m.2 with
  | .branch .. | .test .. => true
  | _ => false

def eligible (a b : Mark) :=
  (decision a && isOuter b) || (isOuter a && decision b)

-- Track both the absolute position of a sample and the number of
-- preceding outer markers, which locates it in the transfer log.
def place (i count : Nat) (m : Mark) : List (Nat × Nat × Mark) :=
  match m.2 with
  | .sample _ => [(i,count,m)]
  | _ => []

def samples (i count : Nat) : Line → List (Nat × Nat × Mark)
  | [] => []
  | m :: ms => place i count m ++ samples (i+1) (count + (isOuter m).toNat) ms

def Changed (xs ys : Line) : Prop :=
  xs ≠ ys ∧
  xs.filter isOuter = ys.filter isOuter ∧
  xs.filter (fun m => !isOuter m) = ys.filter (fun m => !isOuter m) ∧
  (∀ r, xs.filterMap (outer r) = ys.filterMap (outer r)) ∧
  xs.filterMap project = ys.filterMap project ∧
  xs.filterMap probe = ys.filterMap probe ∧
  ∀ i n, samples i n xs = samples i n ys

theorem swap (pre post : Line) {a b : Mark} (ok : eligible a b = true) :
    Changed (pre ++ a :: b :: post) (pre ++ b :: a :: post) := by
  induction pre with
  | nil =>
    obtain ⟨t,x⟩ := a
    obtain ⟨u,y⟩ := b
    cases x <;> cases y <;> simp [eligible, isOuter, decision] at ok
    all_goals simp [Changed, isOuter, outer, project, probe, samples, place]
  | cons m pre ih =>
    obtain ⟨ne, outside, inside, headers, locals, tests, positions⟩ := ih
    refine ⟨fun h => ne (List.cons.inj h).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.filter_cons, outside]
    · simp only [List.cons_append, List.filter_cons, inside]
    · intro r
      simp only [List.cons_append, List.filterMap_cons, headers]
    · simp only [List.cons_append, List.filterMap_cons, locals]
    · simp only [List.cons_append, List.filterMap_cons, tests]
    · intro i n
      simp only [List.cons_append, samples, positions]

theorem ticks (pre post : Line) (a b : Mark) :
    (pre ++ a :: b :: post).map Prod.fst = (pre ++ b :: a :: post).map Prod.fst ↔
      a.1 = b.1 := by
  simp [eq_comm]

-- Pairing a line with its own tail never crosses a call boundary.
abbrev Pair := (Mark × Mark) × Nat
def pairs (xs : Line) : List Pair :=
  (xs.zip xs.tail).zipIdx.filter fun p => eligible p.1.1 p.1.2

theorem adjacent {xs : Line} {a b : Mark} {j : Nat} :
    ((a,b),j) ∈ pairs xs ↔
      xs[j]? = some a ∧ xs[j+1]? = some b ∧ eligible a b = true := by
  simp only [pairs, List.mem_filter, List.mk_mem_zipIdx_iff_getElem?,
    List.getElem?_zip_eq_some, List.getElem?_tail, and_assoc]

def flipped (xs : Line) (a b : Mark) (j : Nat) :=
  xs.take j ++ b :: a :: xs.drop (j+2)

theorem witnessed {xs : Line} {a b : Mark} {j : Nat} (atPair : ((a,b),j) ∈ pairs xs) :
    Changed xs (flipped xs a b j) ∧
    (xs.map Prod.fst = (flipped xs a b j).map Prod.fst ↔ a.1 = b.1) := by
  obtain ⟨left, right, ok⟩ := adjacent.mp atPair
  obtain ⟨la, rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨lb, rfl⟩ := List.getElem?_eq_some_iff.mp right
  have old : xs.take j ++ xs[j] :: xs[j+1] :: xs.drop (j+2) = xs := by
    rw [← List.drop_eq_getElem_cons lb, ← List.drop_eq_getElem_cons la, List.take_append_drop]
  have changed := swap (xs.take j) (xs.drop (j+2)) ok
  have clock := ticks (xs.take j) (xs.drop (j+2)) xs[j] xs[j+1]
  rw [old] at changed clock
  exact ⟨changed, clock⟩

def inventory := schedule.flatMap pairs

theorem counts :
    inventory.length = 182 ∧
    (inventory.filter (fun p => p.1.1.1 == p.1.2.1)).length = 162 := by decide +kernel

-- Call ten checks the capacity after growth, then appends at tick 3.
theorem append :
    let xs := schedule[9]?.getD []
    let d : Mark := (3,.test 28 1 2 0)
    let t := LocalTimeline.move 3 1
    Changed xs (flipped xs d t 17) ∧ xs.map Prod.fst = (flipped xs d t 17).map Prod.fst := by
  have atPair : ((((3,.test 28 1 2 0) : Mark),LocalTimeline.move 3 1),17) ∈
      pairs (schedule[9]?.getD []) := by decide +kernel
  exact ⟨(witnessed atPair).1, (witnessed atPair).2.mpr rfl⟩

run_cmd do
  checkNativeProofAxioms ``swap
  checkNativeProofAxioms ``ticks
  checkNativeProofAxioms ``adjacent
  checkNativeProofAxioms ``witnessed
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``append

end NativeProof.LocalSwap
