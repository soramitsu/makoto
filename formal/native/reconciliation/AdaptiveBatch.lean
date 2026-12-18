import AdaptiveInduction
import AdaptiveSelector

/-!
Indexed execution of the common typed record_batch projection. A column
reader supplies the fields of a Row at an index, independently of slice
lengths. Neither the reader nor a supplied list length controls loop exit.
Each loop checks its own index before invoking the projected column reads.

The selector is evaluated once on the kind column, after both gates. The
adaptive fast helper is a parameter. Its law below is an explicit premise
corresponding to the separately replayed Core row refutations. The Python
structural projection and correspondence with those refutations are trusted.
-/
namespace NiuePay.Batch.AdaptiveBatch
open DeltaLedger DeltaPublish DeltaColumns
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Columns := Nat → Row
abbrev Select := Word → (Nat → BitVec 8) → Option Bool
abbrev Record := Totals → Row → Word → Bool → Option (Totals × Nat)

def RowLaw (record : Record) : Prop :=
  ∀ d r left mixed, d.ch < top → d.wh < top → d.p < top → d.qh < top → d.ph < top →
    record d r left mixed = some (if code r = 0 then advance d r else d, code r)

private instance (s n) : Decidable (guardCore s n) := by
  unfold guardCore
  infer_instance

private instance (d k) : Decidable (Headroom d k) := by
  unfold Headroom
  infer_instance

/-- Failure of either call precondition is a fault in this projection. -/
def invoke (record : Record) (d : Totals) (r : Row) (left : Word) (mixed : Bool) :=
  if 0 < left ∧ Headroom d left.toNat then record d r left mixed else none

def fast (record : Record) (mixed : Bool) (n : Lengths) (s : Totals) (data : Columns)
    (d : Totals) (i : Word) : Nat → Option (Outcome Totals)
  | 0 => if i < n.kind then none else finished s d i n.kind
  | fuel + 1 =>
    if i < n.kind then
      match arguments n i (data i.toNat) with
      | none => none
      | some (r, left) =>
        match invoke record d r left mixed with
        | none => none
        | some (next, rc) =>
          if rc ≠ 0 then refused s next i rc
          else if i.toNat + 1 < 2^64 then fast record mixed n s data next (i + 1) fuel else none
    else finished s d i n.kind

def slow (n : Lengths) (data : Columns) (t : Totals) (i : Word) : Nat → Option (Outcome Totals)
  | 0 => if i < n.kind then none else some ⟨t, n.kind, 0⟩
  | fuel + 1 =>
    if i < n.kind then
      match slowArguments n i (data i.toNat) with
      | none => none
      | some r =>
        match DeltaChecked.rowCore t r with
        | none => none
        | some (next, rc) =>
          if rc ≠ 0 then some ⟨next, i, rc⟩
          else if i.toNat + 1 < 2^64 then slow n data next (i + 1) fuel else none
    else some ⟨t, n.kind, 0⟩

def run (pick : Select) (record : Record) (n : Lengths) (s : Totals) (data : Columns) :=
  match shapeCore n s with
  | some out => some out
  | none =>
    if guardCore s n.kind then
      match pick n.kind (fun j => (data j).k) with
      | none => none
      | some mixed => fast record mixed n s data (initialCore s) 0 n.kind.toNat
    else slow n data s 0 n.kind.toNat

/-- The reference list is derived from the same typed columns. -/
def rows (data : Columns) (i : Nat) : Nat → List Row
  | 0 => []
  | k+1 => data i :: rows data (i+1) k

theorem length (data : Columns) (i k : Nat) : (rows data i k).length = k := by
  induction k generalizing i <;> simp [rows, *]

variable {n : Lengths} {s d u : Totals} {i : Word} {record : Record} {pick : Select}

/-- When called, the index, remaining count and seven capacity bounds are
all justified. In particular the five strict bounds of RowLaw hold even for
a final refusal. The caller may pass either selector result. -/
theorem reached (law : RowLaw record) (valid : n.valid) (ok : guardCore s n.kind)
    (inside : i < n.kind) (live : Live s d u i.toNat)
    (space : Headroom u (n.kind.toNat - i.toNat)) (r : Row) (mixed : Bool) :
    arguments n i r = some (r, n.kind - i) ∧
    invoke record d r (n.kind - i) mixed =
      some (if code r = 0 then advance d r else d, code r) := by
  obtain ⟨positive, room, _⟩ := DeltaBatch.rowCall ok valid.1 live inside space r
  refine ⟨reads valid inside r, ?_⟩
  rw [invoke, if_pos ⟨positive, room⟩]
  obtain ⟨_, _, c, w, p, q, f⟩ := room
  have pos := BitVec.lt_def.mp positive
  change 0 < (n.kind - i).toNat at pos
  apply law <;> apply BitVec.lt_def.mpr <;> omega

theorem fastEq (law : RowLaw record) (valid : n.valid) (ok : guardCore s n.kind)
    (mixed : Bool) (data : Columns) (fuel : Nat) (idx : i.toNat + fuel = n.kind.toNat)
    (live : Live s d u i.toNat) (space : Headroom u fuel) :
    fast record mixed n s data d i fuel =
      DeltaExecution.loop s d i n.kind (rows data i.toNat fuel) := by
  induction fuel generalizing d u i with
  | zero =>
    have last : i = n.kind := BitVec.eq_of_toNat_eq (by omega)
    rw [fast, rows, DeltaExecution.loop, if_pos last, if_neg (by rw [BitVec.lt_def]; omega)]
  | succ k ih =>
    have inside := BitVec.lt_def.mpr (show i.toNat < n.kind.toNat by omega)
    have add : i.toNat + 1 < 2^64 := by have bound := valid.1; omega
    have inc := increment valid (BitVec.lt_def.mp inside)
    have left : Headroom u (n.kind.toNat - i.toNat) := by
      rw [show n.kind.toNat - i.toNat = k+1 by omega]
      exact space
    obtain ⟨read, call⟩ := reached law valid ok inside live left (data i.toNat) mixed
    simp only [fast, rows, DeltaExecution.loop, if_pos inside, read, call, if_pos add]
    by_cases accept : code (data i.toNat) = 0
    · simp only [accept, ne_eq, not_true_eq_false, if_false, if_true]
      have one : step u (data i.toNat) = ((step u (data i.toNat)).1, 0) :=
        Prod.ext rfl ((status space _).symm.trans accept)
      rw [← inc]
      apply ih (u := (step u (data i.toNat)).1) (by omega)
      · rw [inc]
        exact live.next (by have bound := valid.1; omega) space one
      · exact roomRemaining space one
    · rw [if_neg accept, if_pos accept, if_neg accept]

theorem slowEq (valid : n.valid) (data : Columns) (fuel : Nat)
    (idx : i.toNat + fuel = n.kind.toNat) (t : Totals) :
    slow n data t i fuel = DeltaTotal.slowLoop n t i (rows data i.toNat fuel) := by
  induction fuel generalizing i t with
  | zero =>
    have last : i = n.kind := BitVec.eq_of_toNat_eq (by omega)
    rw [slow, rows, DeltaTotal.slowLoop, if_pos last, if_neg (by rw [BitVec.lt_def]; omega)]
  | succ k ih =>
    have inside := BitVec.lt_def.mpr (show i.toNat < n.kind.toNat by omega)
    have add : i.toNat + 1 < 2^64 := by have bound := valid.1; omega
    have inc := increment valid (BitVec.lt_def.mp inside)
    simp only [slow, rows, DeltaTotal.slowLoop, if_pos inside, slowReads valid inside,
      DeltaChecked.rowEq, if_pos add, ne_eq, ite_not]
    rw [← inc, ih (show (i + 1).toNat + k = n.kind.toNat by omega)]

theorem invalid (bad : ¬n.valid) (data : Columns) :
    run pick record n s data = some ⟨s, 0, 7⟩ := by
  rw [run, invalidShape bad]

theorem fallback (valid : n.valid) (small : ¬guardCore s n.kind) (data : Columns) :
    run pick record n s data = DeltaTotal.run n s (rows data 0 n.kind.toNat) := by
  rw [run, validShape valid, DeltaTotal.run,
    (DeltaInput.fallback _ _ _).mpr ⟨valid, small⟩]
  simp only [if_neg small]
  exact slowEq valid data _ (by simp) s

theorem selected (law : RowLaw record) (valid : n.valid) (ok : guardCore s n.kind)
    (data : Columns) {mixed : Bool}
    (decided : pick n.kind (fun j => (data j).k) = some mixed) :
    run pick record n s data = DeltaTotal.run n s (rows data 0 n.kind.toNat) := by
  have eq := fastEq (s := s) (i := 0) (u := s) (d := initialCore s) law valid ok mixed
    data n.kind.toNat (by simp) (by rw [initialEq]; exact empty s)
    (capacity ((guardEq _ _).mp ok) valid.1)
  rw [run, validShape valid, DeltaTotal.run, DeltaInput.selected valid ok,
      DeltaBatch.runEq valid.1, DeltaExecution.run]
  simp only [if_pos ok, decided, eq, show (0 : Word).toNat = 0 from rfl]
  cases DeltaExecution.loop s (initialCore s) 0 n.kind (rows data 0 n.kind.toNat) <;> rfl

def execute := run (Selector.execute Selector.released)

/-- Executing the released selector cannot introduce a failure, including
when an empty or malformed input is passed to record_batch. -/
theorem agreement (law : RowLaw record) (n : Lengths) (s : Totals) (data : Columns) :
    execute record n s data = DeltaTotal.run n s (rows data 0 n.kind.toNat) := by
  unfold execute
  by_cases valid : n.valid
  · by_cases ok : guardCore s n.kind
    · exact selected law valid ok data (Selector.exactResult _ _)
    · exact fallback valid ok data
  · rw [invalid valid, DeltaTotal.run, DeltaInput.invalid valid]

theorem batch (law : RowLaw record) (n : Lengths) (s : Totals) (data : Columns) :
    ∃ out, execute record n s data = some out ∧
      BatchPost n s (rows data 0 n.kind.toNat) out ∧
      (roomLoop step n s (rows data 0 n.kind.toNat)).returns .entry out := by
  rw [agreement law]
  exact DeltaTotal.batch _ _ _ (fun _ => length _ _ _)

theorem readAt (data : Columns) (i k j : Nat) (lt : j < k) :
    (rows data i k)[j]? = some (data (i + j)) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [rows, List.getElem?_cons_succ, ih (i+1) j (by omega), Nat.add_right_comm]
      rfl

open NiuePay.A64

/-- The selector and the machine model choose the same fast row head
for any permutation of the sampled comparisons. -/
theorem choice (n : Lengths) (data : Columns) (order : List Nat)
    (perm : order.Perm (List.range 256)) :
    Selector.execute Selector.released n.kind (fun j => (data j).k) =
      some (Adaptive.mixed n (Selector.sample (fun j => (data j).k) order)) :=
  Selector.matchesSample _ _ _ perm

/-- Both executions see the same column values. The path representation,
ABI and establishment of the four path equations remain external. -/
theorem paths (law : RowLaw record) {p : Adaptive.Paths} (h : Adaptive.Equations p)
    (n : Lengths) (s : Totals) (data : Columns) (order : List Nat)
    (perm : order.Perm (List.range 256)) :
    let count := Selector.sample (fun j => (data j).k) order
    Selector.execute Selector.released n.kind (fun j => (data j).k) =
        some (Adaptive.mixed n count) ∧
    Adaptive.walk p n s (fun j => some (data j)) n.kind.toNat (p.enter n s count) =
        execute record n s data := by
  refine ⟨choice n data order perm, ?_⟩
  rw [agreement law]
  apply Adaptive.agreementRead h _ _ _ _ (fun _ => length _ _ _)
  intro j lt
  rw [readAt data _ _ j lt, Nat.zero_add]

#print axioms length
#print axioms reached
#print axioms fastEq
#print axioms slowEq
#print axioms invalid
#print axioms fallback
#print axioms selected
#print axioms agreement
#print axioms batch
#print axioms readAt
#print axioms choice
#print axioms paths
end NiuePay.Batch.AdaptiveBatch
