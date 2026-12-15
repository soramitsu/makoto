import DeferredSpec

/-!
Connect finite instruction paths to the typed deferred batch. The
executor follows the index, branch and live totals returned by each
path. A failed path, an absent row or an exhausted loop budget yields
none. The proof uses only rows at the reached indices. Empty inputs
and malformed shapes return before any read.
-/
namespace NiuePay.A64.Deferred
open NiuePay.Batch NiuePay.Batch.DeltaLedger
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

abbrev Entry := Lengths → Totals → Option Cut
abbrev Fast := Lengths → Totals → Totals → Word → Row → Option Cut
abbrev Slow := Lengths → Totals → Word → Row → Option Cut

def walk (fast : Fast) (slow : Slow) (n : Lengths) (s : Totals)
    (read : Nat → Option Row) : Nat → Option Cut → Option (Outcome Totals)
  | _, none => none
  | _, some (.done out) => some out
  | 0, some (.loop _ _ _) => none
  | fuel+1, some (.loop selected i d) =>
    match read i.toNat with
    | none => none
    | some r => walk fast slow n s read fuel
        (if selected then fast n s d i r else slow n d i r)

def execute (entry : Entry) (fast : Fast) (slow : Slow)
    (n : Lengths) (s : Totals) (rows : List Row) : Option (Outcome Totals) :=
  walk fast slow n s (fun j => rows[j]?) n.kind.toNat (entry n s)

private def Slice (read : Nat → Option Row) (i : Word) (rows : List Row) :=
  ∀ j, j < rows.length → read (i.toNat + j) = rows[j]?

private theorem nextRow {n : Lengths} {i : Word} {r : Row} {tail : List Row}
    {read : Nat → Option Row} (valid : n.valid)
    (size : i.toNat + (r :: tail).length = n.kind.toNat)
    (slice : Slice read i (r :: tail)) :
    read i.toNat = some r ∧ i < n.kind ∧ (i+1).toNat = i.toNat + 1 ∧
    (i+1).toNat + tail.length = n.kind.toNat ∧ Slice read (i+1) tail := by
  rw [List.length_cons] at size
  have lt : i.toNat < n.kind.toNat := by omega
  have inc := increment valid lt
  refine ⟨slice 0 (by simp), BitVec.lt_def.mpr lt, inc, by omega, ?_⟩
  intro j hj
  rw [inc, Nat.add_assoc, Nat.add_comm 1 j]
  exact slice (j+1) (by simpa using hj)

theorem fastWalk (fast : Fast) (slow : Slow)
    (hFast : ∀ (n : Lengths) s d i r, i < n.kind →
      fast n s d i r = some (fastSpec n s d i r))
    (n : Lengths) (s d : Totals) (i : Word) (rows : List Row) (read : Nat → Option Row)
    (valid : n.valid) (inside : i.toNat + rows.length = n.kind.toNat)
    (nonempty : rows ≠ []) (slice : Slice read i rows) :
    walk fast slow n s read rows.length (some (.loop true i d)) =
      some (scan s d i.toNat rows) := by
  induction rows generalizing d i with
  | nil => exact (nonempty rfl).elim
  | cons r tail ih =>
    obtain ⟨row, lt, inc, nextSize, nextRead⟩ := nextRow valid inside slice
    simp only [walk, row, if_true, hFast n s d i r lt, fastSpec, scan]
    by_cases ok : code r = 0
    · rw [if_pos ok, if_pos ok]
      by_cases last : i+1 = n.kind
      · have stop : tail = [] := List.eq_nil_of_length_eq_zero (by rw [last] at nextSize; omega)
        rw [if_pos last, stop, walk, scan, ← inc, last, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have rest : tail ≠ [] := by
          intro h
          rw [h, List.length_nil, Nat.add_zero] at nextSize
          exact last (BitVec.eq_of_toNat_eq nextSize)
        rw [if_neg last, ih _ _ nextSize rest nextRead, inc]
    · rw [if_neg ok, if_neg ok, walk, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem slowWalk (fast : Fast) (slow : Slow)
    (hSlow : ∀ (n : Lengths) d i r, i < n.kind → slow n d i r = some (slowSpec n d i r))
    (n : Lengths) (s d : Totals) (i : Word) (rows : List Row) (read : Nat → Option Row)
    (valid : n.valid) (inside : i.toNat + rows.length = n.kind.toNat)
    (nonempty : rows ≠ []) (slice : Slice read i rows) :
    walk fast slow n s read rows.length (some (.loop false i d)) =
      DeltaTotal.slowLoop n d i rows := by
  induction rows generalizing d i with
  | nil => exact (nonempty rfl).elim
  | cons r tail ih =>
    obtain ⟨row, lt, inc, nextSize, nextRead⟩ := nextRow valid inside slice
    have safe : i.toNat + 1 < 2^64 := by rw [← inc]; exact (i+1).isLt
    obtain ⟨u, rc, checked⟩ : ∃ u rc, step d r = (u, rc) :=
      ⟨(step d r).1, (step d r).2, rfl⟩
    simp only [walk, row, Bool.false_eq_true, if_false,
      hSlow n d i r lt, slowSpec, checked, DeltaTotal.slowLoop,
      if_pos lt, DeltaColumns.slowReads valid lt, DeltaChecked.rowEq, if_pos safe]
    by_cases ok : rc = 0
    · rw [if_pos ok, if_pos ok]
      by_cases last : i+1 = n.kind
      · have stop : tail = [] := List.eq_nil_of_length_eq_zero (by rw [last] at nextSize; omega)
        rw [if_pos last, stop, walk, DeltaTotal.slowLoop, if_pos last]
      · have rest : tail ≠ [] := by
          intro h
          rw [h, List.length_nil, Nat.add_zero] at nextSize
          exact last (BitVec.eq_of_toNat_eq nextSize)
        rw [if_neg last, ih _ _ nextSize rest nextRead]
    · rw [if_neg ok, if_neg ok, walk]

variable (entry : Entry) (fast : Fast) (slow : Slow)
  (hEntry : ∀ n s, entry n s = some (entrySpec n s))
  (hFast : ∀ (n : Lengths) s d i r, i < n.kind → fast n s d i r = some (fastSpec n s d i r))
  (hSlow : ∀ (n : Lengths) d i r, i < n.kind → slow n d i r = some (slowSpec n d i r))

include hEntry hFast hSlow in
theorem agreementRead (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat)
    (read : Nat → Option Row) (h : ∀ j, j < n.kind.toNat → read j = rows[j]?) :
    walk fast slow n s read n.kind.toNat (entry n s) = DeltaTotal.run n s rows := by
  rw [hEntry, entrySpec]
  by_cases valid : n.valid
  · rw [if_pos valid]
    have len := size valid
    by_cases zero : n.kind = 0
    · have empty : rows = [] := List.eq_nil_of_length_eq_zero (by rw [len, zero]; rfl)
      rw [if_pos zero, walk]
      apply Eq.symm
      apply DeltaTotal.exactRun valid len
      rw [empty]
      exact ⟨[], [], rfl, rfl, .nil s, rfl⟩
    have nonempty : rows ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at len
      exact zero (BitVec.eq_of_toNat_eq len.symm)
    have slice : Slice read 0 rows := by
      intro j hj
      change read (0 + j) = _
      rw [Nat.zero_add]
      exact h j (by rwa [← len])
    have start : (0 : Word).toNat + rows.length = n.kind.toNat := by simp [len]
    rw [if_neg zero]
    by_cases guard : guardOK s n.kind
    · obtain ⟨out, actual, post, _⟩ := DeltaTotal.batch n s rows size
      have checked := (post.shape.resolve_left (fun hbad => hbad.1 valid)).2
      rw [if_pos guard, actual, ← len,
        fastWalk fast slow hFast n s _ 0 rows read valid start nonempty slice]
      exact congrArg some (exactScan guard valid.1 len checked)
    · have no : ¬ DeltaPublish.guardCore s n.kind := mt (DeltaPublish.guardEq s n.kind).mp guard
      rw [if_neg guard, DeltaTotal.run, (DeltaInput.fallback n s rows).mpr ⟨valid, no⟩, ← len]
      exact slowWalk fast slow hSlow n s s 0 rows read valid start nonempty slice
  · rw [if_neg valid, walk, DeltaTotal.run, DeltaInput.invalid valid]

include hEntry hFast hSlow in
theorem agreement (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    execute entry fast slow n s rows = DeltaTotal.run n s rows :=
  agreementRead entry fast slow hEntry hFast hSlow n s rows size (fun j => rows[j]?) (fun _ _ => rfl)

include hEntry hFast hSlow in
theorem batch (n : Lengths) (s : Totals) (rows : List Row)
    (size : n.valid → rows.length = n.kind.toNat) :
    ∃ out, execute entry fast slow n s rows = some out ∧ BatchPost n s rows out ∧
      (roomLoop step n s rows).returns .entry out := by
  rw [agreement entry fast slow hEntry hFast hSlow n s rows size]
  exact DeltaTotal.batch n s rows size

#print axioms fastWalk
#print axioms slowWalk
#print axioms agreementRead
#print axioms agreement
#print axioms batch
end NiuePay.A64.Deferred
