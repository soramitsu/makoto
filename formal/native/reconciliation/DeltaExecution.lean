import DeltaPublish

/-!
The fast path uses the projected guard, initialization and both
publications. The row validator and updates are the independent
DeltaLedger definitions. The simulation starts before the first
row and derives the live state at each exit. The fallback, typed
column reads and compilation of the loop itself are outside this model.
-/

namespace NiuePay.Batch.DeltaExecution
open DeltaLedger DeltaPublish
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

/-- The remaining list supplies the row at i. Its length must agree
with the remaining indices for a complete traversal. A refusal
terminates immediately, without reading the suffix. -/
def loop (s d : Totals) (i n : Word) : List Row → Option (Outcome Totals)
  | [] => if i = n then finished s d i n else none
  | r :: tail =>
    if i < n then
      if code r = 0 then loop s (advance d r) (i + 1) n tail
      else refused s d i (code r)
    else none

private instance (s n) : Decidable (guardCore s n) := by
  unfold guardCore
  infer_instance

/-- A false guard leaves this fast path unselected. -/
def run (s : Totals) (n : Word) (rows : List Row) : Option (Outcome Totals) :=
  if guardCore s n then loop s (initialCore s) 0 n rows else none

variable {s u : Totals} {n : Word} {rows : List Row} {out : Outcome Totals}

/-- Derive the invariant and actual continuation after each accepted
prefix. In particular, the same accumulator must serve every suffix. -/
theorem heads (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (commits : Accepted step s rows u) (len : rows.length ≤ n.toNat) :
    ∃ (d : Totals) (i : Word), i.toNat = rows.length ∧ Live s d u i.toNat ∧
      Headroom u (n.toNat - i.toNat) ∧
      ∀ tail, run s n (rows ++ tail) = loop s d i n tail := by
  induction commits with
  | nil =>
    refine ⟨initialCore s, 0, rfl, ?_, ?_, ?_⟩
    · rw [initialEq]
      exact empty s
    · simpa using capacity ((guardEq _ _).mp ok) small
    · intro tail
      rw [run, if_pos ok, List.nil_append]
  | @snoc t next done row prior one ih =>
    simp only [List.length_append, List.length_singleton] at len ⊢
    obtain ⟨d, i, used, live, space, path⟩ := ih (by omega)
    have inside : i < n := BitVec.lt_def.mpr (by omega)
    have more : (i + 1).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show n.toNat - i.toNat = n.toNat - (i.toNat+1)+1 by omega] at space
    refine ⟨advance d row, i + 1, more.trans (by rw [used]), ?_, ?_, ?_⟩
    · rw [more]
      exact live.next (by omega) space one
    · rw [more]
      exact roomRemaining space one
    · intro tail
      rw [List.append_assoc, path, List.singleton_append, loop, if_pos inside,
          status space, one, if_pos rfl]

/-- Includes the empty batch. The projected success block receives the
exact final index, so the returned count also equals the input length. -/
theorem completed (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (commits : Accepted step s rows u) (size : rows.length = n.toNat) :
    run s n rows = some ⟨u, n, 0⟩ := by
  obtain ⟨d, i, used, live, _, path⟩ := heads ok small commits (Nat.le_of_eq size)
  have last : i = n := BitVec.eq_of_toNat_eq (used.trans size)
  subst i
  have finish := path []
  rw [List.append_nil, loop, if_pos rfl, success live ok small] at finish
  exact finish

/-- The failing row is excluded from the count and from the three
maintenance amounts. The assertion covers any unexamined suffix. -/
theorem stopped {row : Row} {rc : Nat} (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (commits : Accepted step s rows u) (inside : rows.length < n.toNat)
    (fail : step u row = (u, rc)) (bad : rc ≠ 0) (tail : List Row) :
    run s n (rows ++ row :: tail) = some ⟨u, BitVec.ofNat 64 rows.length, rc⟩ := by
  obtain ⟨d, i, used, live, space, path⟩ := heads ok small commits (Nat.le_of_lt inside)
  have lt : i < n := BitVec.lt_def.mpr (by omega)
  have index : BitVec.ofNat 64 rows.length = i := by
    rw [← used, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [show n.toNat - i.toNat = n.toNat - (i.toNat+1)+1 by omega] at space
  rw [path, loop, if_pos lt, status space, fail, if_neg bad, index]
  exact refusal live ok small lt rc

theorem exactRun (ok : guardCore s n) (small : n.toNat ≤ 65535)
    (size : rows.length = n.toNat) (checked : Exact step s rows out) :
    run s n rows = some out := by
  obtain ⟨done, tail, rfl, used, commits, stop⟩ := checked
  cases tail with
  | nil =>
    change out.code = 0 at stop
    rw [List.append_nil] at size ⊢
    have last : n = out.accepted := BitVec.eq_of_toNat_eq (size.symm.trans used)
    rw [completed ok small commits size, last, ← stop]
  | cons row rest =>
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ step out.totals row = (out.totals, out.code) at stop
    rw [List.length_append, List.length_cons] at size
    rw [stopped ok small commits (by omega) stop.2.2 stop.1, used,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Both outcomes include the first refusal code, accepted length and
the full seven sums. The opening totals and input rows are arbitrary. -/
theorem batch (shape : Lengths) (s : Totals) (rows : List Row)
    (valid : shape.valid) (size : rows.length = shape.kind.toNat)
    (ok : guardCore s shape.kind) :
    ∃ out, run s shape.kind rows = some out ∧ BatchPost shape s rows out ∧
      (roomLoop step shape s rows).returns .entry out ∧
      scan s (initial s) 0 rows = out := by
  obtain ⟨out, post, ret, scanEq⟩ := DeltaLedger.batch shape s rows (fun _ => size)
  refine ⟨out, ?_, post, ret, scanEq valid ((guardEq _ _).mp ok)⟩
  rcases post.shape with ⟨invalid, _⟩ | ⟨_, checked⟩
  · exact (invalid valid).elim
  · exact exactRun ok valid.1 size checked

#print axioms heads
#print axioms completed
#print axioms stopped
#print axioms exactRun
#print axioms batch
end NiuePay.Batch.DeltaExecution
