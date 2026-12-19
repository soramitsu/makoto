import LinkedMemory

/-! One execution supplies both the final memory and the list of return
registers for the decoded closure tests. The only memory available to a
subsequent call is the one returned by the previous batch. -/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes Driver
open CallerInput.A64.ClosureCalls (ResultPair)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def series (p : Fetch.Program) (x : Regs) (slide : Word) (scratch : Word → Regs) :
    Nat → Word → Memory → Option (List ResultPair × Memory)
  | 0, lo, m => if lo < 1000000 then none else some ([],m)
  | fuel+1, lo, m => do
    if lo < 1000000 then
      let hi := upper .timed 65535 1000000 lo
      let (pair, after) ← one p x slide (scratch lo) lo m
      if pair.2 ≠ 0 then return ([pair], after)
      if pair.1 ≠ hi - lo then none
      else
        let (rest, last) ← series p x slide scratch fuel hi after
        return (pair :: rest, last)
    else return ([],m)

theorem traverse {p : Fetch.Program} {x : Regs} {m last : Memory} {b : Bases} {data : Data}
    {s : Totals} {e : Exit} {slide : Word}
    (valid : Layout m (x 31) (x 20) 1000000 b data) (initial : Stores.RecordAt m (x 31) s)
    (ran : drive (Fetch.invoke p) .timed (window (supply x m b data slide) data)
      (x 31) 65535 1000000 16 0 m = some (e,last)) (scratch : Word → Regs) :
    ∃ seen, Fetch.observed p (window (supply x m b data slide) data) (x 31) 16 0 m = some seen ∧
      series p x slide scratch 16 0 m = some (seen,last) := by
  let inputs := window (supply x m b data slide) data
  suffices ∀ (fuel i : Nat) (mem : Memory) (t : Totals), i < 16 → Continuous (x 31) m mem →
      Stores.RecordAt mem (x 31) t →
      drive (Fetch.invoke p) .timed inputs (x 31) 65535 1000000 fuel (blockStart i) mem =
        some (e,last) →
      ∃ seen, Fetch.observed p inputs (x 31) fuel (blockStart i) mem = some seen ∧
        series p x slide scratch fuel (blockStart i) mem = some (seen,last) from
    this 16 0 m s (by decide) (fun _ _ => .inl rfl) initial ran
  intro fuel
  induction fuel with
  | zero =>
    intro i mem t index _ _ h
    have active : blockStart i < 1000000 := by
      rw [BitVec.lt_def, (schedule i index).1]
      change _ < 1000000
      omega
    rw [drive, if_pos active] at h
    contradiction
  | succ fuel ih =>
    intro i mem t index live ledger h
    obtain ⟨lo, _, _, _, more, lastStep⟩ := schedule i index
    have active : blockStart i < 1000000 := by
      rw [BitVec.lt_def, lo]
      change _ < 1000000
      omega
    obtain ⟨out, next, call, record, kept, step⟩ :=
      stepAt p valid live ledger slide (scratch (blockStart i)) i index
    rw [drive, if_pos active] at h
    rw [Fetch.observed, if_pos active, series, if_pos active]
    unfold inputs
    unfold inputs at h
    unfold blockEnd at call
    simp only [call, step, Option.bind_eq_bind, Option.bind_some, Option.pure_def, true_and] at h ⊢
    by_cases failed : BitVec.ofNat 8 out.code ≠ 0
    · rw [if_pos failed] at h
      cases h
      rw [if_pos failed, if_pos failed]
      exact ⟨_, rfl, rfl⟩
    rw [if_neg failed] at h
    rw [if_neg failed, if_neg failed]
    split at h
    next => cases h
    next complete =>
      simp only [if_neg complete]
      by_cases later : i < 15
      · have eq := (more later).1
        unfold blockEnd at eq
        rw [eq] at h
        rw [eq]
        obtain ⟨seen, obs, walked⟩ := ih (i+1) next out.totals (by omega) kept record h
        unfold inputs at obs
        rw [obs, walked]
        exact ⟨_, rfl, rfl⟩
      · have done := (lastStep (by omega)).2.1
        unfold blockEnd at done
        rw [done] at h
        rw [done]
        cases fuel <;> rw [drive, if_neg (by decide)] at h <;> cases h <;>
          rw [Fetch.observed, if_neg (by decide), series, if_neg (by decide)] <;>
          exact ⟨_, rfl, rfl⟩

#print axioms traverse
end NiuePay.A64.Residual.Adapter
