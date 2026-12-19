import ResidualDriver

/-!
A timed chain aborts on an unexpected refusal. The reusable record_all
service instead returns a global offset and byte code. The independent
slice benchmark starts each call from its own seed, including after a
failed block. All three use the same half-open windows.
-/
namespace NiuePay.A64.Residual.Driver
open NiuePay.Batch Bytes Chain
open DeltaStream (observe Report)
open AdaptiveBatch (rows)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {base width n : Word} {mode : Mode} {data : Data} {s : Totals} {m : Memory}
    {supply : Supply} {fuel : Nat}

def reference (s : Totals) (data : Data) (n : Word) :=
  observe s 0 (rows data 0 n.toNat)

def Completes (base : Word) (mode : Mode) (width n : Word) (r : Report)
    (supply : Supply) (fuel : Nat) (m : Memory) (e : Exit) (after : Memory) :=
  run mode supply base width n fuel 0 m = some (e, after) ∧
  Matches mode width n r e ∧ Stores.RecordAt after base r.totals

theorem start (limit : Limits mode width n) (views : Views base data mode width n supply)
    (initial : Stores.RecordAt m base s) (enough : n.toNat ≤ fuel * width.toNat) :
    ∃ e after, Completes base mode width n (reference s data n) supply fuel m e after := by
  have first := linked (lo := 0) limit views initial fuel (Nat.zero_le _)
    (fun _ => ⟨0, (Nat.zero_mul _).symm⟩) enough
  exact first

/-- Width, call-site policy and scratch memory may differ. The reported
index, status and every final ledger byte agree for the same input. -/
theorem rechunk {otherWidth : Word} {otherMode : Mode} {other : Supply} {fuel' : Nat}
    (initial : Stores.RecordAt m base s)
    (a : Limits mode width n) (left : Views base data mode width n supply)
    (enough : n.toNat ≤ fuel * width.toNat)
    (b : Limits otherMode otherWidth n) (right : Views base data otherMode otherWidth n other)
    (enough' : n.toNat ≤ fuel' * otherWidth.toNat) :
    ∃ x y u v, Completes base mode width n (reference s data n) supply fuel m x u ∧
      Completes base otherMode otherWidth n (reference s data n) other fuel' m y v ∧
      x.index = y.index ∧ x.code = y.code ∧
      ∀ j k, j < 12 → k < 8 → u (Stores.address base j k) = v (Stores.address base j k) := by
  obtain ⟨x, u, hx⟩ := start a left initial enough
  obtain ⟨y, v, hy⟩ := start b right initial enough'
  refine ⟨x, y, u, v, hx, hy, BitVec.eq_of_toNat_eq (hx.2.1.1.trans hy.2.1.1.symm),
    BitVec.eq_of_toNat_eq (hx.2.1.2.1.trans hy.2.1.2.1.symm), ?_⟩
  intro j k hj hk
  rw [hx.2.2.bytes j k hj hk, hy.2.2.bytes j k hj hk]

/-- A machine call can fail only after the exact successful prefix.
Starting a fresh chunk does not reset which global row was refused. -/
private theorem prefixAux {first : Totals} {done : List Row}
    (past : Accepted step first done s) (xs : List Row) :
    let r := observe s done.length xs
    ∃ before rest, done ++ xs = before ++ rest ∧ before.length = r.accepted ∧
      Accepted step first before r.totals ∧
      match rest with
      | [] => r.code = 0
      | row :: _ => r.code ≠ 0 ∧ r.code ≤ 6 ∧ step r.totals row = (r.totals, r.code) := by
  induction xs generalizing s done with
  | nil => exact ⟨done, [], rfl, rfl, past, rfl⟩
  | cons row tail ih =>
    obtain ⟨t, rc, h⟩ : ∃ t rc, step s row = (t, rc) :=
      ⟨_, _, rfl⟩
    by_cases ok : rc = 0
    · subst rc
      have next := ih (Accepted.snoc past h)
      simpa only [observe, h, if_true, List.append_assoc, List.singleton_append,
        List.length_append, List.length_singleton] using next
    · have stable : t = s := by simpa [h] using stepLaw.unchanged s row (by simpa [h] using ok)
      subst t
      have bounded : rc ≤ 6 := by simpa [h] using stepLaw.bounded s row
      simp only [observe, h, if_neg ok]
      exact ⟨done, row :: tail, rfl, rfl, past, ok, bounded, h⟩

theorem exactPrefix {r : Report} {e : Exit} {xs : List Row} (same : r = observe s 0 xs)
    (matchExit : Matches mode width n r e) :
    Exact step s xs ⟨r.totals, e.index, e.code.toNat⟩ := by
  subst r
  unfold Exact
  dsimp only
  rw [matchExit.1, matchExit.2.1]
  obtain ⟨xs₁, xs₂, split, used, steps, stop⟩ := prefixAux (Accepted.nil s) xs
  refine ⟨xs₁, xs₂, split, used, steps, ?_⟩
  cases xs₂ <;> exact stop

def blockStart (i : Nat) := BitVec.ofNat 64 i * (65535 : Word)
def blockEnd (i : Nat) := upper .timed 65535 1000000 (blockStart i)

theorem schedule (i : Nat) (index : i < 16) :
    (blockStart i).toNat = i * 65535 ∧
    (blockEnd i).toNat = min ((i+1)*65535) 1000000 ∧
    0 < (blockEnd i - blockStart i).toNat ∧
    (blockEnd i - blockStart i).toNat ≤ 65535 ∧
    (i < 15 → blockEnd i = blockStart (i+1) ∧ (blockEnd i - blockStart i).toNat = 65535) ∧
    (i = 15 → blockStart i = 983025 ∧ blockEnd i = 1000000 ∧
      (blockEnd i - blockStart i).toNat = 16975) := by
  have startAt (j : Nat) (small : j ≤ 16) : (blockStart j).toNat = j * 65535 := by
    rw [blockStart, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      show (65535 : Word).toNat = 65535 from rfl, Nat.mod_eq_of_lt (by omega)]
  have lo := startAt i (by omega)
  have active : (blockStart i).toNat < (1000000 : Word).toNat := by
    change _ < 1000000
    omega
  obtain ⟨hi, asc, _, size, bound⟩ := bounds (mode := .timed) (width := 65535)
    ⟨by decide, by decide, fun _ => by decide⟩ active
  change (blockEnd i).toNat = min ((blockStart i).toNat + 65535) 1000000 at hi
  change (blockEnd i - blockStart i).toNat = (blockEnd i).toNat - (blockStart i).toNat at size
  refine ⟨lo, by rw [hi, lo, Nat.succ_mul], by omega, by omega, ?_, ?_⟩
  · intro full
    have next := startAt (i+1) (by omega)
    exact ⟨BitVec.eq_of_toNat_eq (by omega), by omega⟩
  · intro last
    subst i
    exact ⟨by decide, by decide, by decide⟩

/-- Only the sixteen scheduled views are required. On timed success
the assertion for every returned count held. A refusal instead retains
the local count and exposes the first rejected index for diagnosis. -/
theorem million (initial : Stores.RecordAt m base s)
    (prepared : ∀ i, i < 16 → View base data (blockStart i) (blockEnd i)
      (supply (blockStart i) (blockEnd i))) :
    let r := reference s data 1000000
    ∃ e after, Completes base .timed 65535 1000000 r supply 16 m e after ∧
      Exact step s (rows data 0 1000000) ⟨r.totals, e.index, e.code.toNat⟩ ∧
      (e.passed = true ↔ r.code = 0) ∧
      (e.passed = true → e.index = 1000000) := by
  have limit : Limits .timed 65535 1000000 := ⟨by decide, by decide, fun _ => by decide⟩
  have views : Views base data .timed 65535 1000000 supply := by
    rintro lo active ⟨i, atLo⟩
    change lo.toNat < 1000000 at active
    change lo.toNat = i * 65535 at atLo
    have index : i < 16 := by omega
    have same : lo = blockStart i := BitVec.eq_of_toNat_eq (atLo.trans (schedule i index).1.symm)
    subst lo
    exact prepared i index
  obtain ⟨e, after, result⟩ := start (fuel := 16) limit views initial (by decide)
  refine ⟨e, after, result, exactPrefix rfl result.2.1, ?_⟩
  have code := result.2.1.2.1
  have status := result.2.1.2.2
  cases e with
  | done last => exact ⟨iff_of_true rfl code.symm, fun _ => status⟩
  | refusal lo hi count rc =>
    have bad : rc ≠ 0 := status.2.2.2.2.1
    exact ⟨iff_of_false (by simp [Exit.passed]) (fun h => bad (BitVec.eq_of_toNat_eq (code.trans h))),
      fun h => by contradiction⟩

/-- A slice trial uses its own seed. The local accepted count and code
are retained without stopping any later independent trials. -/
theorem independent {p : Part} (i : Nat) (index : i < 16)
    (initial : Stores.RecordAt m base s)
    (view : View base data (blockStart i) (blockEnd i) p) :
    ∃ out after, Publication.invoke (prepare base m p.mem) p.x p.sp = some (out, after) ∧
      Stores.RecordAt after base out.totals ∧
      Exact step s (rows data (i * 65535) (if i < 15 then 65535 else 16975)) out := by
  obtain ⟨out, after, result, bytes, exactRows⟩ := Publication.one base m s p initial view.ready
  obtain ⟨lo, hi, _⟩ := schedule i index
  rw [slice view, lo, hi] at exactRows
  rw [show min ((i+1)*65535) 1000000 - i*65535 =
    (if i < 15 then 65535 else 16975) by split <;> omega] at exactRows
  exact ⟨_, _, result, bytes, exactRows⟩

#print axioms start
#print axioms rechunk
#print axioms exactPrefix
#print axioms schedule
#print axioms million
#print axioms independent
end NiuePay.A64.Residual.Driver
