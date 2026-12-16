import DeltaTotal

/-!
Lift the projected call to arbitrarily many well-shaped chunks. The
caller accumulates an unbounded accepted count and stops immediately
on a refusal. No two chunks need to select the same capacity branch.
-/
namespace NiuePay.Batch.DeltaStream
open DeltaTotal

structure Report where
  totals : Totals
  accepted : Nat
  code : Nat

def shape (n : Nat) : Lengths :=
  let w := BitVec.ofNat 64 n
  ⟨w, w, w, w, w, w, w, w⟩

/-- The comparison scans rows one at a time without any chunk boundaries. -/
def observe (s : Totals) (k : Nat) : List Row → Report
  | [] => ⟨s, k, 0⟩
  | r :: rs =>
    let (t, rc) := step s r
    if rc = 0 then observe t (k + 1) rs else ⟨t, k, rc⟩

def drive (s : Totals) (k : Nat) : List (List Row) → Option Report
  | [] => some ⟨s, k, 0⟩
  | rows :: chunks =>
    match run (shape rows.length) s rows with
    | none => none
    | some out =>
      let j := k + out.accepted.toNat
      if out.code = 0 then drive out.totals j chunks
      else some ⟨out.totals, j, out.code⟩

variable {s t : Totals} {xs : List Row} {out : Outcome Totals}

private theorem sized {n : Nat} (small : n ≤ 65535) :
    (shape n).valid ∧ n = (shape n).kind.toNat := by
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [shape, Lengths.valid, eq, small, and_self]

private theorem walk (commit : Accepted step s xs t) (k : Nat) (tail : List Row) :
    observe s k (xs ++ tail) = observe t (k + xs.length) tail := by
  induction commit generalizing tail with
  | nil => rfl
  | @snoc u v done r _ one ih =>
    rw [List.append_assoc, ih, List.singleton_append, observe, one]
    simp only [if_true, List.length_append, List.length_singleton, Nat.add_assoc]

theorem extend (checked : Exact step s xs out) (k : Nat) (tail : List Row) :
    observe s k (xs ++ tail) =
      if out.code = 0 then observe out.totals (k + out.accepted.toNat) tail
      else ⟨out.totals, k + out.accepted.toNat, out.code⟩ := by
  obtain ⟨done, rest, rfl, used, commits, stop⟩ := checked
  rw [List.append_assoc, walk commits, used]
  cases rest with
  | nil =>
    change out.code = 0 at stop
    rw [if_pos stop, List.nil_append]
  | cons r rs =>
    change out.code ≠ 0 ∧ out.code ≤ 6 ∧ step out.totals r = (out.totals, out.code) at stop
    simp only [List.cons_append, observe, stop.2.2, if_neg stop.1]

theorem chunks (s : Totals) (k : Nat) (parts : List (List Row))
    (small : ∀ xs ∈ parts, xs.length ≤ 65535) :
    drive s k parts = some (observe s k parts.flatten) := by
  induction parts generalizing s k with
  | nil => rfl
  | cons xs more ih =>
    obtain ⟨valid, size⟩ := sized (small xs (by simp))
    obtain ⟨result, actual, post, _⟩ := batch (shape xs.length) s xs (fun _ => size)
    have checked := (post.shape.resolve_left (fun h => h.1 valid)).2
    rw [drive, actual, List.flatten_cons, extend checked]
    have rest : ∀ ys ∈ more, ys.length ≤ 65535 := fun ys hy => small ys (by simp [hy])
    by_cases ok : result.code = 0 <;> simp only [ok, if_true, if_false, ih _ _ rest]

theorem regroup (s : Totals) (left right : List (List Row))
    (a : ∀ xs ∈ left, xs.length ≤ 65535) (b : ∀ xs ∈ right, xs.length ≤ 65535)
    (same : left.flatten = right.flatten) :
    drive s 0 left = drive s 0 right := by
  rw [chunks _ _ left a, chunks _ _ right b, same]

/-- Replaying the entire unaccepted suffix from the returned totals
immediately refuses at offset zero. No row is credited a second time. -/
theorem retry (small : xs.length ≤ 65535)
    (actual : run (shape xs.length) s xs = some out) (bad : out.code ≠ 0) :
    let rest := xs.drop out.accepted.toNat
    run (shape rest.length) out.totals rest = some ⟨out.totals, 0, out.code⟩ := by
  obtain ⟨valid, size⟩ := sized small
  obtain ⟨result, first, post, _⟩ := batch (shape xs.length) s xs (fun _ => size)
  have eq := Option.some.inj (first.symm.trans actual)
  subst result
  have checked := (post.shape.resolve_left (fun h => h.1 valid)).2
  obtain ⟨done, rest, rfl, used, _, stop⟩ := checked
  have shrunk : rest.length ≤ 65535 := by rw [List.length_append] at small; omega
  obtain ⟨good, len⟩ := sized shrunk
  dsimp only
  rw [← used, List.drop_left]
  apply exactRun good len
  refine ⟨[], rest, rfl, rfl, .nil _, ?_⟩
  cases rest with
  | nil => exact (bad stop).elim
  | cons r rs => exact stop

#print axioms extend
#print axioms chunks
#print axioms regroup
#print axioms retry
end NiuePay.Batch.DeltaStream

