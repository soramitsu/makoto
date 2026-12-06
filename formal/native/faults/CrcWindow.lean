import FieldWindows

namespace Norito.Native.Diagnostics.CrcWindow
open FieldWindows

/-- The positive checksum path returns via the helper whenever the complete range is valid.
    The empty return, invalid-range arithmetic and the helper tail transfer use the incoming
    X1 (start), X2 (end), and the 16-byte input descriptor's second word (length). -/
def certified (code : Array Nat) (base dest helper : Nat) :=
  matchRule code base (0, [0xa9bf7bfd,0x910003fd,0xaa0203e8,0xeb010042,.cond 9 31,
    0xa9402809,0xeb0a011f,.cond 9 34,0xeb01014a,0x9a8a33ea,0xaa2103eb,
    0x8b0b0108,0xeb08015f,.cond 9 dest]) &&
  matchRule code base (31, [0xd2800000,0xa8c17bfd,0xd65f03c0,0x8b010121,0xd2800000,0xa8c17bfd]) &&
  (code[37]?).any (fun w => w >>> 26 == 5 && relative (base+37*4) (bits w 0 26) 26 4 == some helper)

inductive Exit | empty | hardware | bounds | scalar deriving DecidableEq

/-- In the fallthrough range calculation, SUBS/CSEL saturates len-start at zero.
    MVN(start) followed by ADD(end) produces end-start-1 on the positive branch. -/
def dispatch (start stop len : Word) :=
  if stop ≤ start then Exit.empty
  else if stop ≤ len then Exit.hardware
  else if (if len < start then (0 : Word) else len-start) ≤ stop + ~~~start then Exit.bounds
  else Exit.scalar

theorem exits (start stop len : Word) : dispatch start stop len =
    (if stop ≤ start then .empty else if stop ≤ len then .hardware else .bounds) := by
  unfold dispatch
  by_cases first : stop ≤ start <;> by_cases fast : stop ≤ len <;> simp only [first,fast,if_true,if_false]
  have lo : start.toNat < stop.toNat := Nat.lt_of_not_ge first
  have cut : len.toNat < stop.toNat := Nat.lt_of_not_ge fast
  have maxStart := start.isLt
  have maxStop := stop.isLt
  have complement : (~~~start).toNat = 2^64-1-start.toNat := BitVec.toNat_not
  have trunc : (stop + ~~~start).toNat = stop.toNat-start.toNat-1 := by
    rw [BitVec.toNat_add,complement]
    omega
  have check : (if len < start then (0 : Word) else len-start) ≤ stop + ~~~start := by
    split
    · exact Nat.zero_le _
    · rename_i large
      have within : start ≤ len := Nat.le_of_not_lt large
      change (len-start).toNat ≤ (stop + ~~~start).toNat
      rw [trunc,BitVec.toNat_sub_of_le within]
      omega
  rw [if_pos check]

/-- The source's earliest failing byte index is max(start,len). Every preceding load fits. -/
theorem firstFault (start stop len : Word) :
    dispatch start stop len = .bounds ↔
    ∃ i, start.toNat ≤ i ∧ i < stop.toNat ∧ len.toNat ≤ i ∧
      ∀ j, start.toNat ≤ j → j < i → j < len.toNat := by
  rw [exits]
  constructor
  · intro h
    by_cases e : stop ≤ start
    · simp [e] at h
    by_cases v : stop ≤ len
    · simp [e,v] at h
    have hs : start.toNat < stop.toNat := Nat.lt_of_not_ge e
    have hl : len.toNat < stop.toNat := Nat.lt_of_not_ge v
    exact ⟨max start.toNat len.toNat, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i,lo,hi,bad,_⟩
    have e : ¬ stop.toNat ≤ start.toNat := by omega
    have v : ¬ stop.toNat ≤ len.toNat := by omega
    rw [if_neg (show ¬ stop ≤ start from e), if_neg (show ¬ stop ≤ len from v)]

end Norito.Native.Diagnostics.CrcWindow
