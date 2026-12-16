import Descent

-- The store observer checks the loop's instruction order, local definitions,
-- guards, bounds markers and return sites before instantiating this module.
namespace NativeProof.DemoExecution

open Makoto.Seq (len get)
open NativeProof.StoreDemo

def fits (i : Int) : Prop := 0 ≤ i ∧ i ≤ 18446744073709551615
instance (i : Int) : Decidable (fits i) := by unfold fits; infer_instance

def valid (s : List Int) : Prop :=
  0 ≤ len s ∧ len s ≤ 18446744073709551615 ∧
    ∀ j : Int, 0 ≤ j → j < len s → 0 ≤ get s j ∧ get s j ≤ 255

-- Specialize every original binder to its value in the compiled loop.
-- In particular the cursor advances *before* the saved index is checked.
-- No arbitrary SSA values, branch facts or loop invariants are parameters
-- of the final theorem.
private theorem enter {a b : List Int} (ha : valid a) (hb : valid b) (eq : len a = len b) :
    (0 : Int) ≤ 0 ∧ 0 ≤ len a :=
  comparisonEntry a b (len a) (len b) false 0 (len a) (len a) 0
    ha hb rfl ⟨ha.1, ha.2.1⟩ rfl ⟨hb.1, hb.2.1⟩ (by simp [eq]) rfl
    rfl (by decide) rfl ⟨ha.1, ha.2.1⟩ rfl ⟨ha.1, ha.2.1⟩ rfl (by decide)

theorem iteration {a b : List Int} (ha : valid a) (hb : valid b) (eq : len a = len b)
    (i : Int) (inv : 0 ≤ i ∧ i ≤ len a) (guard : i < len a) :
    (fits (i + 1) ∧ i < len a ∧ i < len b) ∧
    (get a i = get b i →
      (0 ≤ i + 1 ∧ i + 1 ≤ len a) ∧ 0 ≤ len a - i ∧ len a - (i + 1) < len a - i) := by
  have ra : fits (len a) := ⟨ha.1, ha.2.1⟩
  have rb : fits (len b) := ⟨hb.1, hb.2.1⟩
  have ri : fits i := ⟨inv.1, Int.le_trans inv.2 ha.2.1⟩
  have rz : fits 0 := by decide
  have diff : false = decide (len a ≠ len b) := by simp [eq]
  have headCheck : true = decide (i < len a) := by simp [guard]
  have next := comparisonIncrement a b (len a) (len b) false 0 (len a) (len a) 0
    i true i ha hb rfl ra rfl rb diff rfl rfl rz rfl ra rfl ra rfl rz ri inv headCheck rfl rfl ri
  have left := actualIndex a b (len a) (len b) false 0 (len a) (len a) 0
    i true i (i + 1) (i + 1)
    ha hb rfl ra rfl rb diff rfl rfl rz rfl ra rfl ra rfl rz ri inv headCheck rfl rfl ri
    rfl next rfl next
  have byteA := ha.2.2 i inv.1 left
  have right := expectedIndex a b (len a) (len b) false 0 (len a) (len a) 0
    i true i (i + 1) (i + 1) i (get a i)
    ha hb rfl ra rfl rb diff rfl rfl rz rfl ra rfl ra rfl rz ri inv headCheck rfl rfl ri
    rfl next rfl next rfl ri left rfl byteA
  have byteB := hb.2.2 i inv.1 right
  refine ⟨⟨next, left, right⟩, ?_⟩
  intro same
  have cmp : false = decide (get a i ≠ get b i) := by simp [same]
  have step := comparisonStep a b (len a) (len b) false 0 (len a) (len a) 0
    i true i (i + 1) (i + 1) i (get a i) i (get b i) false
    ha hb rfl ra rfl rb diff rfl rfl rz rfl ra rfl ra rfl rz ri inv headCheck rfl rfl ri
    rfl next rfl next rfl ri left rfl byteA rfl ri right rfl byteB cmp rfl
  exact ⟨step, comparisonDecreases a b (len a) (len b) false 0 (len a) (len a) 0
    i true i (i + 1) (i + 1) i (get a i) i (get b i) false
    ha hb rfl ra rfl rb diff rfl rfl rz rfl ra rfl ra rfl rz ri inv headCheck rfl rfl ri
    rfl next rfl next rfl ri left rfl byteA rfl ri right rfl byteB cmp rfl step⟩

-- None means exhaustion or a failed arithmetic or bounds check. The fuel
-- counts iterations, so the final comparison at the head is still possible.
def scan (a b : List Int) : Nat → Nat → Option Bool
  | 0, i => if (i : Int) < len a then none else some true
  | fuel + 1, i =>
    if (i : Int) < len a then
      if fits ((i : Int) + 1) ∧ (i : Int) < len a ∧ (i : Int) < len b then
        if get a i ≠ get b i then some false else scan a b fuel (i + 1)
      else none
    else some true

def sameBytes (a b : List Int) : Option Bool :=
  if len a ≠ len b then some false else scan a b a.length 0

private theorem suffix (a : List Int) (i : Nat) (h : (i : Int) < len a) :
    a.drop i = get a i :: a.drop (i + 1) := by
  have lt : i < a.length := by simpa [len] using h
  rw [List.drop_eq_getElem_cons lt]
  simp [Makoto.Seq.get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

private theorem loopResult {a b : List Int} (ha : valid a) (hb : valid b) (eq : len a = len b)
    (fuel i : Nat) (inv : 0 ≤ (i : Int) ∧ (i : Int) ≤ len a)
    (room : len a - (i : Int) ≤ fuel) :
    scan a b fuel i = some (decide (a.drop i = b.drop i)) := by
  induction fuel generalizing i with
  | zero =>
    have done : ¬ (i : Int) < len a := by omega
    have x : a.length ≤ i := by unfold len at *; omega
    have y : b.length ≤ i := by unfold len at *; omega
    simp [scan, done, List.drop_eq_nil_of_le x, List.drop_eq_nil_of_le y]
  | succ n ih =>
    rw [scan]
    by_cases guard : (i : Int) < len a
    · obtain ⟨safe, advance⟩ := iteration ha hb eq i inv guard
      rw [if_pos guard, if_pos safe, suffix a i guard, suffix b i safe.2.2]
      by_cases same : get a i = get b i
      · obtain ⟨step, _, smaller⟩ := advance same
        have next := ih (i + 1) (by simpa using step) (by omega)
        simp [same, next]
      · simp [same]
    · have x : a.length ≤ i := by unfold len at *; omega
      have y : b.length ≤ i := by unfold len at *; omega
      simp [guard, List.drop_eq_nil_of_le x, List.drop_eq_nil_of_le y]

theorem sameBytesCorrect (a b : List Int) (ha : valid a) (hb : valid b) :
    sameBytes a b = some (decide (a = b)) := by
  unfold sameBytes
  by_cases eq : len a = len b
  · have h := loopResult ha hb eq a.length 0 (by simpa using enter ha hb eq) (by simp [len])
    simpa [eq] using h
  · have diff : a ≠ b := by intro e; exact eq (congrArg len e)
    simp [eq, diff]

run_cmd do
  checkNativeProofAxioms ``iteration
  checkNativeProofAxioms ``sameBytesCorrect

-- The table may return arbitrary valid bytes. No relation between
-- successive replies is assumed in the caller proof.
inductive Read where
  | hit (data : {xs : List Int // valid xs})
  | miss
  | error

abbrev Reply := Bool × List Int
def green : List Int := [103,114,101,101,110]
def key : List Int := [99,111,108,111,117,114]
def outOfMemory : List Int := [111,117,116,32,111,102,32,109,101,109,111,114,121]

theorem greenValid : valid green := by
  refine ⟨by decide, by decide, ?_⟩
  intro j lo hi
  have bound : j < 5 := hi
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with h | h | h | h | h <;> subst j <;> decide

def display : Bool → Read → Reply
@display@

def expected (want : Bool) : Read → Reply
  | .hit data => (want && decide (data.val = green), data.val ++ [10])
  | .miss => (!want, [45, 10])
  | .error => (false, outOfMemory ++ [10])

theorem displayCorrect (want : Bool) (r : Read) : display want r = expected want r := by
  cases r with
  | hit data =>
    cases want
    · rfl
    · change (if sameBytes data.val green = some true then _ else _) = _
      rw [sameBytesCorrect data.val green data.property greenValid]
      by_cases eq : data.val = green <;> simp [eq, expected]
  | miss => cases want <;> rfl
  | error => cases want <;> rfl

inductive Op where
  | create
  | put (k bytes : List Int)
  | read (k : List Int)
  | erase (k : List Int)
  | undo
deriving DecidableEq

structure Replies where
  first : Bool
  second : Bool
  before : Read
  deleted : Option Bool
  during : Read
  restored : Option Bool
  after : Read

structure Run where
  status : Nat
  calls : List Op
  output : List Int
deriving DecidableEq

def stop (n : Nat) : Run := ⟨n, [], []⟩
def record (op : Op) (text : List Int) (rest : Run) : Run :=
  ⟨rest.status, op :: rest.calls, text ++ rest.output⟩
def branch (op : Op) (r : Reply) (yes no : Run) : Run :=
  record op r.2 (if r.1 then yes else no)

-- The true, false and error arms of delete and undo are explored separately.
-- The observer combines the latter two only if both continuations coincide.
def entry (x : Replies) : Run :=
  @entry@

-- Independently specified calls in order. A failing operation contributes
-- its own output, then stops the run before the next call.
def required (x : Replies) : List (Op × Reply) :=
  [(.create, true, []),
   (.put key [114,101,100], x.first, []),
   (.put key green, x.second, []),
   (.read key, expected true x.before),
   (.erase key, decide (x.deleted = some true), []),
   (.read key, expected false x.during),
   (.undo, decide (x.restored = some true), []),
   (.read key, expected true x.after)]

def untilFailure : List (Op × Reply) → Run
  | [] => stop 0
  | (op, ok, text) :: rest =>
    record op text (if ok then untilFailure rest else stop 1)

theorem allPaths (x : Replies) : entry x = untilFailure (required x) := by
  unfold entry
  simp only [displayCorrect]
  rfl

private theorem accepted (l : List (Op × Reply)) :
    (untilFailure l).status = 0 ↔ ∀ t ∈ l, t.2.1 = true := by
  induction l with
  | nil => simp [untilFailure, stop]
  | cons t rest ih =>
    rcases t with ⟨op, ok, text⟩
    cases ok <;> simp [untilFailure, record, stop, ih]

def correctHit : Read → Prop
  | .hit data => data.val = green
  | _ => False

private theorem hit (r : Read) : (expected true r).1 = true ↔ correctHit r := by
  cases r <;> simp [expected, correctHit]

private theorem missing (r : Read) : (expected false r).1 = true ↔ r = .miss := by
  cases r <;> simp [expected]

theorem success (x : Replies) : (entry x).status = 0 ↔
    x.first = true ∧ x.second = true ∧ correctHit x.before ∧ x.deleted = some true ∧
    x.during = .miss ∧ x.restored = some true ∧ correctHit x.after := by
  rw [allPaths, accepted]
  simp [required, hit, missing]

-- The failure that once incorrectly returned zero. Even with arbitrary
-- subsequent replies no undo or third lookup can appear in the trace.
theorem failedReadAfterDeletion (later : Option Bool) (last : Read) :
    entry ⟨true, true, .hit ⟨green, greenValid⟩, some true, .error, later, last⟩ =
      ⟨1, [.create, .put key [114,101,100], .put key green, .read key, .erase key, .read key],
       green ++ [10] ++ outOfMemory ++ [10]⟩ := by
  rw [allPaths]
  rfl

private def wrongDisplay : Bool → Read → Reply
@wrong@

private def ignoredRead (x : Replies) : Run :=
  @ignored@

private theorem wrongError : wrongDisplay false .error = (true, outOfMemory ++ [10]) := by
  rfl

private theorem falseSuccess :
    ignoredRead ⟨true, true, .hit ⟨green, greenValid⟩, some true, .error, some true,
      .hit ⟨green, greenValid⟩⟩ =
      ⟨0, [.create, .put key [114,101,100], .put key green, .read key, .erase key, .read key, .undo,
           .read key], green ++ [10] ++ outOfMemory ++ [10] ++ green ++ [10]⟩ := by
  unfold ignoredRead
  simp only [displayCorrect]
  rfl

run_cmd do
  checkNativeProofAxioms ``wrongError
  checkNativeProofAxioms ``falseSuccess
  checkNativeProofAxioms ``displayCorrect
  checkNativeProofAxioms ``allPaths
  checkNativeProofAxioms ``success
  checkNativeProofAxioms ``failedReadAfterDeletion
end NativeProof.DemoExecution
