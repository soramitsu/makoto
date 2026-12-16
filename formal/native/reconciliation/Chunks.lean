import Linked

/-!
Composition of linked record_batch calls over equal-length columns. Each
chunk supplies a list of rows. A successful return passes its entire totals
record to the next call. A refusal ends the run immediately. The external
driver, construction of slices and the clock are outside this theorem.
-/
namespace NiuePay.Batch

def chunkLengths (rows : List Row) : Lengths :=
  let n := BitVec.ofNat 64 rows.length
  ⟨n, n, n, n, n, n, n, n⟩

abbrev ChunkCall (initial : Totals) (rows : List Row) (out : Outcome Totals) : Prop :=
  let n := chunkLengths rows
  (batchMachine (start n initial) (advance n) rows).returns .entry out

def addOffset (front back : Outcome Totals) : Outcome Totals :=
  ⟨back.totals, front.accepted + back.accepted, back.code⟩

/-- A run consists solely of actual linked returns. No postcondition is
assumed in the definition, including on the stopping call. -/
inductive ChunkRun : Totals → List (List Row) → Outcome Totals → Prop where
  | nil (initial) : ChunkRun initial [] ⟨initial, 0, 0⟩
  | stop {initial rows chunks out} : ChunkCall initial rows out → out.code ≠ 0 →
      ChunkRun initial (rows :: chunks) out
  | next {initial rows chunks front back} : ChunkCall initial rows front → front.code = 0 →
      ChunkRun front.totals chunks back → ChunkRun initial (rows :: chunks) (addOffset front back)

variable {initial : Totals} {rows : List Row} {chunks : List (List Row)}
  {out other : Outcome Totals}

theorem ChunkRun.unique (run : ChunkRun initial chunks out)
    (second : ChunkRun initial chunks other) : out = other := by
  induction run generalizing other with
  | nil => cases second; rfl
  | stop call nz =>
    cases second with
    | stop call' _ => exact call.unique call'
    | next call' ok _ => cases call.unique call'; contradiction
  | next call ok _ ih =>
    cases second with
    | stop call' nz => cases call.unique call'; contradiction
    | next call' _ more =>
      cases call.unique call'
      rw [ih more]

private theorem appendAccepted {t u : Totals} {xs ys : List Row}
    (left : Accepted step initial xs t) (right : Accepted step t ys u) :
    Accepted step initial (xs ++ ys) u := by
  induction right with
  | nil => simpa using left
  | snoc _ update ih =>
    rw [← List.append_assoc]
    exact .snoc ih update

private theorem afterFailure (front : Exact step initial rows out) (nz : out.code ≠ 0)
    (later : List Row) : Exact step initial (rows ++ later) out := by
  obtain ⟨done, rest, rfl, used, accepted, stop⟩ := front
  cases rest with
  | nil => exact (nz stop).elim
  | cons row tail =>
    exact ⟨done, row :: (tail ++ later), by rw [List.append_assoc]; rfl, used, accepted, stop⟩

private theorem afterSuccess {later : List Row} {back : Outcome Totals}
    (front : Exact step initial rows out) (ok : out.code = 0)
    (rest : Exact step out.totals later back)
    (fitsIndex : (rows ++ later).length < 2^64) :
    Exact step initial (rows ++ later) (addOffset out back) := by
  have all := front.bounds.2.2.mp ok
  have committed : Accepted step initial rows out.totals := by
    obtain ⟨done, remaining, rfl, _, accepted, stop⟩ := front
    cases remaining with
    | nil => simpa using accepted
    | cons => exact (stop.1 ok).elim
  have bound := rest.bounds.2.1
  rw [List.length_append] at fitsIndex
  have noWrap : out.accepted.toNat + back.accepted.toNat < 2^64 := by omega
  obtain ⟨done, remaining, split, used, accepted, stop⟩ := rest
  refine ⟨rows ++ done, remaining, by rw [split, List.append_assoc], ?_,
    appendAccepted committed accepted, stop⟩
  change (rows ++ done).length = (out.accepted + back.accepted).toNat
  rw [List.length_append, BitVec.toNat_add, Nat.mod_eq_of_lt noWrap, all, used]

private theorem runChunks (initial : Totals) (chunks : List (List Row))
    (small : ∀ c ∈ chunks, c.length ≤ 65535) (fitsIndex : chunks.flatten.length < 2^64) :
    ∃ out, ChunkRun initial chunks out ∧ Exact step initial chunks.flatten out := by
  induction chunks generalizing initial with
  | nil => exact ⟨_, .nil initial, [], [], rfl, rfl, .nil initial, rfl⟩
  | cons rows tail ih =>
    have bound := small rows (by simp)
    have size : rows.length = (chunkLengths rows).kind.toNat := by
      change rows.length = (BitVec.ofNat 64 rows.length).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have shape : (chunkLengths rows).valid :=
      ⟨by rw [← size]; exact bound, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨first, call, _, post⟩ := linkedBatch (chunkLengths rows) initial rows (fun _ => size)
    have front := (post.shape.resolve_left fun bad => bad.1 shape).2
    rw [List.flatten_cons] at fitsIndex
    by_cases ok : first.code = 0
    · have fit : tail.flatten.length < 2^64 := by
        rw [List.length_append] at fitsIndex
        omega
      obtain ⟨back, run, valid⟩ :=
        ih first.totals (fun c mem => small c (List.mem_cons_of_mem _ mem)) fit
      exact ⟨_, .next call ok run, afterSuccess front ok valid fitsIndex⟩
    · exact ⟨first, .stop call ok, afterFailure front ok tail.flatten⟩

structure ChunksPost (initial : Totals) (rows : List Row) (out : Outcome Totals) : Prop where
  exactPrefix : Exact step initial rows out
  bounds : out.code ≤ 6 ∧ out.accepted.toNat ≤ rows.length
  complete : out.code = 0 ↔ out.accepted.toNat = rows.length
  refused : out.code ≠ 0 → out.accepted.toNat < rows.length ∧
    ∃ r, rows[out.accepted.toNat]? = some r ∧ Failure out.totals r out.code
  validRows : ∀ r ∈ rows.take out.accepted.toNat, r.valid
  totals : Sums initial out.totals (fun weight => ((rows.take out.accepted.toNat).map weight).sum)
  conserves : wide out.totals.ch out.totals.cl + wide out.totals.wh out.totals.wl +
    wide initial.sh initial.sl = wide initial.ch initial.cl + wide initial.wh initial.wl +
    wide out.totals.sh out.totals.sl

def ChunksResult (initial : Totals) (chunks : List (List Row)) : Prop :=
  ∃ out, ChunkRun initial chunks out ∧ (∀ other, ChunkRun initial chunks other → out = other) ∧
    ChunksPost initial chunks.flatten out

/-- Over all representable global row counts, linked calls implement a single
validated prefix of the concatenated input, including empty chunks. -/
theorem linkedChunks (initial : Totals) (chunks : List (List Row))
    (small : ∀ c ∈ chunks, c.length ≤ 65535) (fitsIndex : chunks.flatten.length < 2^64) :
    ChunksResult initial chunks := by
  obtain ⟨out, run, exactPrefix⟩ := runChunks initial chunks small fitsIndex
  obtain ⟨code, count, full⟩ := exactPrefix.bounds
  refine ⟨out, run, fun _ second => run.unique second, exactPrefix, ⟨code, count⟩, full,
    ?_, exactPrefix.validRows, exactPrefix.totals, exactPrefix.conserves⟩
  intro nz
  exact ⟨by omega, exactPrefix.failure nz⟩

/-- The timed partition has fifteen full chunks and one shorter final call.
No assumption about the validity or success of any row is needed. -/
theorem millionReceipts (initial : Totals) (chunks : List (List Row))
    (sizes : chunks.map List.length = List.replicate 15 65535 ++ [16975]) :
    chunks.flatten.length = 1000000 ∧ ChunksResult initial chunks := by
  have million : chunks.flatten.length = 1000000 := by
    rw [List.length_flatten, sizes]
    decide
  refine ⟨million, linkedChunks initial chunks ?_ (by omega)⟩
  intro c mem
  have size : c.length ∈ chunks.map List.length := List.mem_map_of_mem mem
  rw [sizes, List.mem_append, List.mem_replicate, List.mem_singleton] at size
  omega

#print axioms linkedChunks
#print axioms millionReceipts

end NiuePay.Batch
