import RoomStores
import RoomComplete

/-!
Construct the successful trace from the contents of the input columns.
The supplied ranges come from the measured closure. Neither the successful
return of a batch nor a bound on any sum is an input to validMillion.
-/
namespace NiuePay.A64.Room
open NiuePay.Batch ColumnMemory RecordMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private def plan (n : Lengths) : List (Word × Word) → Nat → Bool
  | [], start => start == n.kind.toNat
  | (lo, hi) :: tail, start =>
    (lo.toNat == start) && decide (validRange n lo hi) && plan n tail hi.toNat

variable {n : Lengths} {m : Memory} {base : Bases} {rows : List Row}
  {tp sp : Word} {t : Totals} {ranges : List (Word × Word)} {first : Nat}

attribute [local irreducible] machine entry iteration fromMemory roomCoreMachine

/-- The unused space after each slice is measured against the entire suffix,
so a large contribution or a low-word carry cannot invalidate a later call. -/
private theorem constructCalls (backing : Backing m base n rows)
    (valid : ∀ r ∈ rows, r.valid) (input : Represents m tp t)
    (sep : Separation base n .pay tp sp)
    (fits : Headroom t (n.kind.toNat - first))
    (planned : plan n ranges first = true) :
    ∃ last, Calls base n tp sp m ranges last := by
  induction ranges generalizing m t first with
  | nil => exact ⟨m, .nil m⟩
  | cons pair tail ih =>
    obtain ⟨lo, hi⟩ := pair
    simp only [plan, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at planned
    obtain ⟨⟨start, good⟩, rest⟩ := planned
    have guard : wrapper n lo hi = some (hi - lo) := by rw [wrapperGuard, if_pos good]
    have writes : ∀ i : Word, ∀ _ : Totals, i.toNat < (hi - lo).toNat →
        LocalWrites m m base n .pay tp sp := fun _ _ _ => ⟨sep, fun _ ne => (ne rfl).elim⟩
    obtain ⟨out, post, _, run, stored, _, _, next⟩ :=
      physicalCall (snapshot := fun _ _ => m) backing good input sep writes
    have selected : ∀ r ∈ selection rows lo hi, r.valid := by
      intro r mem
      exact valid r (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    have size := sliceSize backing good
    have room : Headroom t ((selection rows lo hi).length + (n.kind.toNat - hi.toNat)) := by
      have sum : (selection rows lo hi).length + (n.kind.toNat - hi.toNat) =
          n.kind.toNat - first := by
        have low := good.1
        have high := good.2.2.1
        rw [size, sliceLengths, BitVec.toNat_sub_of_le (BitVec.le_def.mpr low)]
        omega
      rw [sum]
      exact fits
    obtain ⟨accepted, code, left⟩ := validBatch (sliceShape good) size post selected room
    obtain ⟨last, more⟩ := ih next stored.bytes.1 left rest
    have full : out = ⟨out.totals, hi - lo, 0⟩ := by
      change out.accepted = hi - lo at accepted
      rw [← accepted, ← code]
    rw [full] at run
    exact ⟨last, .cons (snap := fun _ _ => m) guard input.read writes run (.refl slots) more⟩

/-- All sixteen calls succeed on any million valid rows in the model.
The witness uses stable input bytes. physicalMillion additionally covers
any successful trace with the permitted private writes. -/
theorem validMillion (backing : Backing m base (sliceLengths 1000000) rows)
    (valid : ∀ r ∈ rows, r.valid) (initial : Represents m tp blank)
    (sep : Separation base (sliceLengths 1000000) .pay tp sp) :
    ∃ last final,
      Calls base (sliceLengths 1000000) tp sp m measuredRanges last ∧
      Observed Stored base (sliceLengths 1000000) tp sp m measuredRanges last ∧
      readTotals last tp = some final ∧ Backing last base (sliceLengths 1000000) rows ∧
      RoomRuns (sliceLengths 1000000) rows blank measuredRanges final ∧
      Exact step blank rows ⟨final, 1000000, 0⟩ ∧
      Sums blank final (fun weight => (rows.map weight).sum) ∧
      NiuePay.Batch.wide final.ch final.cl + NiuePay.Batch.wide final.wh final.wl =
        NiuePay.Batch.wide final.sh final.sl := by
  have ranges : plan (sliceLengths 1000000) measuredRanges 0 = true := by decide +kernel
  have room : Headroom blank ((sliceLengths 1000000).kind.toNat - 0) := by
    unfold Headroom
    decide +kernel
  obtain ⟨last, calls⟩ := constructCalls backing valid initial sep room ranges
  obtain ⟨observed, final, read, preserved, core, exactRows, _, sums, conserved⟩ :=
    physicalMillion backing backing.size initial sep calls
  exact ⟨last, final, calls, observed, read, preserved, core, exactRows, sums, conserved⟩

#print axioms validMillion
end NiuePay.A64.Room
