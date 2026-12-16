import ProjectionChunks

/-!
For any representable input length and any opening ledger, recover
the exact global prefix, seven balance equations and first error
class. Replaying the refused suffix may use a different chunk width.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch
open DeltaStream (Report observe)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def outcome (o : Report) : Outcome Totals :=
  ⟨o.totals, BitVec.ofNat 64 o.accepted, o.code⟩

variable {width : Nat} {s : Totals} {rows : List Row} {o : Report}

private theorem scan {t : Totals} {done rest : List Row}
    (length : rows.length < 2^64) (split : rows = done ++ rest)
    (accepted : Accepted step s done t) :
    let result := observe t done.length rest
    result.accepted < 2^64 ∧ Exact step s rows (outcome result) := by
  induction rest generalizing t done with
  | nil =>
    have fit : done.length < 2^64 := by simpa [split] using length
    refine ⟨fit,done,[],split,?_,accepted,rfl⟩
    simp only [observe,outcome,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  | cons r rs ih =>
    simp only [observe]
    by_cases success : (step t r).2 = 0
    · have commit : step t r = ((step t r).1, 0) := Prod.ext rfl success
      have more := ih (done := done ++ [r]) (by simp [split]) (.snoc accepted commit)
      rw [List.length_append,List.length_singleton] at more
      simpa only [if_pos success] using more
    · have fit : done.length < 2^64 := by
        rw [split,List.length_append] at length
        omega
      have reject : step t r = (t,(step t r).2) :=
        Prod.ext (stepLaw.unchanged t r success) rfl
      simp only [if_neg success,stepLaw.unchanged t r success]
      refine ⟨fit,done,r :: rs,split,?_,accepted,success,stepLaw.bounded t r,reject⟩
      simp only [outcome,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]

theorem exactPrefix (size : rows.length < 2^64) (ran : stream width s rows = some o) :
    o.accepted < 2^64 ∧ Exact step s rows (outcome o) := by
  by_cases ok : 0 < width ∧ width ≤ 65535
  · rw [streamEq ok.1 ok.2] at ran
    cases Option.some.inj ran
    exact scan (done := []) (rest := rows) size rfl (.nil _)
  · rw [stream,if_neg ok] at ran
    contradiction

structure Summary (opening : Totals) (input : List Row) (result : Report) : Prop where
  bound : result.accepted ≤ input.length
  complete : result.code = 0 ↔ result.accepted = input.length
  codes : result.code ≤ 6
  valid : ∀ r ∈ input.take result.accepted, r.valid
  sums : Sums opening result.totals (fun w => ((input.take result.accepted).map w).sum)
  conserved : wide result.totals.ch result.totals.cl + wide result.totals.wh result.totals.wl +
    wide opening.sh opening.sl = wide opening.ch opening.cl + wide opening.wh opening.wl +
    wide result.totals.sh result.totals.sl
  failed : result.code ≠ 0 → result.accepted < input.length ∧
    ∃ r, input[result.accepted]? = some r ∧ Failure result.totals r result.code

theorem summary (size : rows.length < 2^64) (ran : stream width s rows = some o) :
    Summary s rows o := by
  obtain ⟨fit,post⟩ := exactPrefix size ran
  have count : (outcome o).accepted.toNat = o.accepted := by
    rw [outcome, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  obtain ⟨codes,bound,complete⟩ := post.bounds
  rw [count] at bound complete
  refine ⟨bound,complete,codes,?_,?_,post.conserves,?_⟩
  · rw [← count]
    exact post.validRows
  · rw [← count]
    exact post.totals
  · intro bad
    have shorter : o.accepted ≠ rows.length := fun h => bad (complete.mpr h)
    have failure := post.failure bad
    rw [count] at failure
    exact ⟨by omega,failure⟩

/-- A counter or amount may be exhausted even when the refused row
is valid. The same failure occurs at index zero on every retry. -/
theorem retry (size : rows.length < 2^64) (ran : stream width s rows = some o)
    (bad : o.code ≠ 0) {other : Nat} (positive : 0 < other) (small : other ≤ 65535) :
    stream other o.totals (rows.drop o.accepted) = some ⟨o.totals,0,o.code⟩ := by
  obtain ⟨fit,done,rest,split,used,_,stop⟩ := exactPrefix size ran
  change done.length = (BitVec.ofNat 64 o.accepted).toNat at used
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at used
  rw [streamEq positive small,split,← used,List.drop_left]
  cases rest with
  | nil => exact (bad stop).elim
  | cons r rs =>
    have fail : step o.totals r = (o.totals,o.code) := stop.2.2
    simp only [observe,fail,if_neg bad]

#print axioms exactPrefix
#print axioms summary
#print axioms retry
end NiuePay.A64.Deferred.Capture.Projection
