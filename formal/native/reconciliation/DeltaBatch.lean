import DeltaRow
import DeltaExecution

/-!
Compose the projected fast entry, row helper and two publications on
typed rows. The loop passes the post-call accumulator to both branches.
The simulation checks the helper preconditions at every reached call,
including the first row that fails. Column loads, the fallback and
machine instructions remain outside this model.
-/
namespace NiuePay.Batch.DeltaBatch
open DeltaLedger DeltaPublish
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def loop (s d : Totals) (i n : Word) : List Row → Option (Outcome Totals)
  | [] => if i = n then finished s d i n else none
  | r :: tail =>
    if i < n then
      match DeltaRow.rowCore d r (n - i) with
      | none => none
      | some (next, rc) =>
        if rc = 0 then loop s next (i + 1) n tail
        else refused s next i rc
    else none

private instance (s n) : Decidable (guardCore s n) := by
  unfold guardCore
  infer_instance

def run (s : Totals) (n : Word) (rows : List Row) : Option (Outcome Totals) :=
  if guardCore s n then loop s (initialCore s) 0 n rows else none

variable {s d u : Totals} {i n : Word} {rows : List Row} {out : Outcome Totals}

/-- The helper receives the positive number of remaining rows.
The live delta fields have room for this entire suffix. -/
theorem rowCall (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (live : Live s d u i.toNat) (inside : i < n)
    (space : Headroom u (n.toNat - i.toNat)) (r : Row) :
    0 < n - i ∧ Headroom d (n - i).toNat ∧
    DeltaRow.rowCore d r (n - i) = some (if code r = 0 then advance d r else d, code r) := by
  have lt := BitVec.lt_def.mp inside
  have remaining := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt lt))
  refine ⟨BitVec.lt_def.mpr ?_, ?_, ?_⟩
  · rw [remaining, show (0 : Word).toNat = 0 from rfl]
    omega
  · obtain ⟨m, sh, _⟩ := capacity ((guardEq _ _).mp ok) small
    obtain ⟨_, _, _, _, p, qh, ph⟩ := space
    obtain ⟨ch, wh⟩ := live.bounds
    obtain ⟨paid, qual, _, fee, _⟩ := live.payments
    have scheduledHi : d.sh = s.sh := congrArg Prod.fst live.frozen.2
    rw [remaining]
    unfold Headroom
    rw [live.frozen.1, scheduledHi, paid, qual, fee]
    have topValue : top.toNat = 18446744073709551615 := rfl
    omega
  · rw [show n.toNat - i.toNat = n.toNat - (i.toNat+1)+1 by omega] at space
    exact DeltaRow.liveEq live (by omega) space r (n - i)

/-- Compare the two loops only on states reached from the same checked
prefix. The live invariant advances exactly when the helper returns zero. -/
theorem loopEq (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (live : Live s d u i.toNat) (space : Headroom u (n.toNat - i.toNat))
    (rows : List Row) :
    loop s d i n rows = DeltaExecution.loop s d i n rows := by
  induction rows generalizing i d u with
  | nil => rfl
  | cons r tail ih =>
    rw [loop, DeltaExecution.loop]
    by_cases inside : i < n
    · have lt := BitVec.lt_def.mp inside
      have eq := (rowCall ok small live inside space r).2.2
      simp only [if_pos inside, eq]
      by_cases accept : code r = 0
      · simp only [if_pos accept]
        have more : (i + 1).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        rw [show n.toNat - i.toNat = n.toNat - (i.toNat+1)+1 by omega] at space
        have one : step u r = ((step u r).1, 0) := Prod.ext rfl ((status space r).symm.trans accept)
        apply ih (u := (step u r).1)
        · rw [more]
          exact live.next (by omega) space one
        · rw [more]
          exact roomRemaining space one
      · simp only [if_neg accept]
    · rw [if_neg inside, if_neg inside]

theorem runEq (small : n.toNat ≤ 65535) (s : Totals) (rows : List Row) :
    run s n rows = DeltaExecution.run s n rows := by
  rw [run, DeltaExecution.run]
  by_cases ok : guardCore s n
  · rw [if_pos ok, if_pos ok]
    apply loopEq ok small (u := s)
    · rw [initialEq]
      exact empty s
    · simpa using capacity ((guardEq _ _).mp ok) small
  · rw [if_neg ok, if_neg ok]

/-- With a valid shape and selected fast path, no projection fails.
The returned outcome agrees with the checked machine and the independent
ledger scan, including at a refusal with an arbitrary remaining suffix. -/
theorem batch (shape : Lengths) (s : Totals) (rows : List Row)
    (valid : shape.valid) (size : rows.length = shape.kind.toNat)
    (ok : guardCore s shape.kind) :
    ∃ out, run s shape.kind rows = some out ∧ BatchPost shape s rows out ∧
      (roomLoop step shape s rows).returns .entry out ∧
      scan s (initial s) 0 rows = out := by
  rw [runEq valid.1]
  exact DeltaExecution.batch shape s rows valid size ok

variable {shape : Lengths}

theorem exact_iff (valid : shape.valid) (size : rows.length = shape.kind.toNat)
    (ok : guardCore s shape.kind) :
    run s shape.kind rows = some out ↔ Exact step s rows out := by
  constructor
  · intro result
    obtain ⟨actual, same, post, _⟩ := batch shape s rows valid size ok
    have eq := Option.some.inj (same.symm.trans result)
    subst actual
    exact (post.shape.resolve_left (fun h => h.1 valid)).2
  · intro checked
    rw [runEq valid.1]
    exact DeltaExecution.exactRun ok valid.1 size checked

/-- All seven equalities are natural-number sums over precisely the
published prefix, even for nonzero or unbalanced opening totals. -/
theorem sums (valid : shape.valid) (size : rows.length = shape.kind.toNat)
    (ok : guardCore s shape.kind) (result : run s shape.kind rows = some out) :
    Sums s out.totals (fun weight => ((rows.take out.accepted.toNat).map weight).sum) :=
  Exact.totals ((exact_iff valid size ok).mp result)

#print axioms rowCall
#print axioms loopEq
#print axioms runEq
#print axioms batch
#print axioms exact_iff
#print axioms sums
end NiuePay.Batch.DeltaBatch
