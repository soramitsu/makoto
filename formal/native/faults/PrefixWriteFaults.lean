import FieldWindows

namespace Norito.Native.Diagnostics.PrefixWriteFaults

/-- This matches all ordinary words in the entry, including both compact loops. The
    first diagnostic is internal to the function body, between the two layout arms. -/
def certificate (code : Array Nat) (base bodyFault lastFault carryFault : Nat) :=
  code.size == 67 && bodyFault == 30 &&
  FieldWindows.matchRule code base (0,[
    0xa9bf7bfd,0x910003fd,0xa9402809,.cb 0x34000002 40,0xf102007f,.cond 3 51,
    0xd280000c,0xaa0303e8,0xd34efd0b,0xd347fd08,0x9100058c,.cb 0xb500000b 8,
    0xd2800000,0xd2800008,0xeb01014b,.cond 3 55,0xeb0b019f,.cond 2 55,0xeb01015f,
    .cond 0 bodyFault,0xaa2103e8,0x8b01012c,0x3219006d,0x3800158d,0xd34efc6d,
    0xd347fc63,.cb 0xb400000d 58,0xd1000508,0xf100056b,.cond 1 22]) &&
  FieldWindows.matchRule code base (40,[
    0xeb010148,0xfa482900,.cond 3 53,0xf8216923,0xb100203f,.cond 2 carryFault,0x91002028,
    0x52800020,0xaa0803e1,0xa8c17bfd,0xd65f03c0,0xeb01015f,.cond 8 59,0xd2800000,
    0xd2800008,0xaa0803e1,0xa8c17bfd,0xd65f03c0,0xcb0803e1,0xeb0a003f,.cond 2 lastFault,
    0x38216923,0x91000428,0x52800020,0xaa0803e1,0xa8c17bfd,0xd65f03c0])

/-- Number of continuation stores after entering the multi-byte compact arm. Both
    ARM64 loops shift by seven and continue exactly when the old value shifted by 14 is nonzero. -/
def count (v : Nat) : Nat := if v / 16384 = 0 then 1 else 1 + count (v/128)
termination_by v
decreasing_by omega

theorem count_le (v : Nat) (large : 128 ≤ v) : count v ≤ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold count
    split
    · omega
    · rename_i carry
      have sub : v/128 < v := by omega
      have hyp := ih _ sub (by omega)
      omega

def widthLoop (v : Nat) (w : Word) : Word :=
  if v / 16384 = 0 then w+1 else widthLoop (v/128) (w+1)
termination_by v
decreasing_by omega

theorem widthCount (v : Nat) (w : Word) : widthLoop v w = w + BitVec.ofNat 64 (count v) := by
  induction v using Nat.strongRecOn generalizing w with
  | ind v ih =>
    rw [widthLoop,count]
    split
    · rfl
    · rename_i more
      rw [ih (v/128) (by omega)]
      simp [BitVec.ofNat_add,BitVec.add_assoc]

inductive Exit | refused | ok (next : Word) | bodyFault | lastFault | carryFault deriving DecidableEq

def endStore (pos len : Word) := if pos < len then Exit.ok (pos+1) else .lastFault

def stores (v : Nat) (avail back len : Word) : Exit :=
  if v / 16384 = 0 then endStore (-back) len
  else if avail-1 = 0 then .bodyFault
  else stores (v/128) (avail-1) (back-1) len
termination_by v
decreasing_by omega

theorem shift7 (v : Word) : (v >>> 7).toNat = v.toNat/128 := by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem zero14 (v : Word) : v >>> 14 = 0 ↔ v.toNat/16384 = 0 := by
  rw [BitVec.toNat_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem widthStep (v w : Word) : widthLoop v.toNat w =
    (if v >>> 14 = 0 then w+1 else widthLoop (v >>> 7).toNat (w+1)) := by
  rw [widthLoop]; simp only [zero14,shift7]

theorem storeStep (v avail back len : Word) : stores v.toNat avail back len =
    (if v >>> 14 = 0 then endStore (-back) len
     else if avail-1 = 0 then .bodyFault else stores (v >>> 7).toNat (avail-1) (back-1) len) := by
  rw [stores]; simp only [zero14,shift7]

theorem storeBound (v : Nat) (len pos : Word) (room : pos.toNat + count v < len.toNat) :
    stores v (len-pos) (~~~pos) len = .ok (pos + BitVec.ofNat 64 (count v) + 1) := by
  induction v using Nat.strongRecOn generalizing pos with
  | ind v ih =>
    rw [count] at room ⊢
    rw [stores]
    split
    · rename_i stop
      simp only [if_pos stop] at room ⊢
      have maxLen := len.isLt
      have next : (pos+1).toNat = pos.toNat+1 := by
        rw [BitVec.toNat_add]; simp; omega
      have fit : pos+1 < len := by change (pos+1).toNat < len.toNat; omega
      have conv : -(~~~pos) = pos+1 := by unfold Word at *; bv_omega
      rw [conv,endStore,if_pos fit]; rfl
    · rename_i more
      simp only [if_neg more] at room ⊢
      have maxLen := len.isLt
      have next : (pos+1).toNat = pos.toNat+1 := by
        rw [BitVec.toNat_add]; simp; omega
      have posFit : pos ≤ len := by change pos.toNat ≤ len.toNat; omega
      have dist := BitVec.toNat_sub_of_le posFit
      have positive : 0 < count (v/128) := by rw [count]; split <;> omega
      have enough : len-pos-1 ≠ 0 := by
        intro eq
        have one : len-pos = 1 := by bv_omega
        rw [one] at dist
        simp at dist
        omega
      rw [if_neg enough]
      have dec : len - pos - 1 = len - (pos+1) := by unfold Word at *; bv_omega
      have comp : ~~~pos - 1 = ~~~(pos+1) := by unfold Word at *; bv_omega
      rw [dec,comp,ih (v/128) (by omega) (pos+1) (by omega)]
      simp [BitVec.ofNat_add, BitVec.add_assoc]

def dispatch (pos len value : Word) (varint : Bool) :=
  if !varint then
    if len < pos ∨ len-pos < 8 then Exit.refused
    else if 2^64 ≤ pos.toNat+8 then .carryFault else .ok (pos+8)
  else if value < 128 then
    if pos < len then endStore pos len else .refused
  else if len < pos ∨ len-pos ≤ widthLoop value.toNat 0 then .refused
  else if pos = len then .bodyFault
  else stores value.toNat (len-pos) (~~~pos) len

theorem dispatchSpec (pos len value : Word) (varint : Bool) :
    let width := if !varint then 8 else if value < 128 then 1 else count value.toNat+1
    dispatch pos len value varint =
      (if pos.toNat+width ≤ len.toNat then .ok (pos+BitVec.ofNat 64 width) else .refused) := by
  dsimp only
  cases varint
  · change (if len < pos ∨ len-pos < 8 then Exit.refused else
      if 2^64 ≤ pos.toNat+8 then .carryFault else .ok (pos+8)) =
      (if pos.toNat+8 ≤ len.toNat then .ok (pos+8) else .refused)
    have hi := len.isLt
    by_cases room : pos.toNat+8 ≤ len.toNat
    · have ord : pos ≤ len := by change pos.toNat ≤ len.toNat; omega
      have width : ¬ len-pos < 8 := by
        change ¬(len-pos).toNat < 8
        rw [BitVec.toNat_sub_of_le ord]; omega
      have cap : ¬(len < pos ∨ len-pos < 8) := not_or.mpr ⟨Nat.not_lt.mpr ord,width⟩
      rw [if_neg cap,if_neg (show ¬ 2^64 ≤ pos.toNat+8 by omega),if_pos room]
    · rw [if_neg room]
      by_cases bad : len < pos
      · rw [if_pos (Or.inl bad)]
      · have ord : pos ≤ len := Nat.le_of_not_lt bad
        have short : len-pos < 8 := by change (len-pos).toNat < 8; rw [BitVec.toNat_sub_of_le ord]; omega
        rw [if_pos (Or.inr short)]
  · change (if value < 128 then (if pos < len then endStore pos len else .refused)
      else if len < pos ∨ len-pos ≤ widthLoop value.toNat 0 then .refused
      else if pos = len then .bodyFault else stores value.toNat (len-pos) (~~~pos) len) =
      (if pos.toNat+(if value < 128 then 1 else count value.toNat+1) ≤ len.toNat
       then .ok (pos+BitVec.ofNat 64 (if value < 128 then 1 else count value.toNat+1)) else .refused)
    by_cases small : value < 128
    · simp only [if_pos small]
      change (if pos < len then endStore pos len else _) = (if pos < len then .ok (pos+1) else _)
      unfold endStore
      split <;> simp_all only
    · simp only [if_neg small,widthCount]
      have eq0 : (0 : Word) + BitVec.ofNat 64 (count value.toNat) = BitVec.ofNat 64 (count value.toNat) := by unfold Word at *; bv_omega
      rw [eq0]
      have bound := count_le value.toNat (show 128 ≤ value.toNat from Nat.le_of_not_lt small)
      have maxV := value.isLt
      have toN : (BitVec.ofNat 64 (count value.toNat)).toNat = count value.toNat := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      by_cases bad : len < pos
      · have fail : ¬pos.toNat + (count value.toNat+1) ≤ len.toNat := by change len.toNat < pos.toNat at bad; omega
        rw [if_pos (Or.inl bad),if_neg fail]
      · have ord : pos ≤ len := Nat.le_of_not_lt bad
        have sub := BitVec.toNat_sub_of_le ord
        by_cases room : pos.toNat + (count value.toNat+1) ≤ len.toNat
        · have sz : ¬len-pos ≤ BitVec.ofNat 64 (count value.toNat) := by
            change ¬(len-pos).toNat ≤ _; rw [sub,toN]; omega
          have ne : pos ≠ len := by intro eq; subst pos; omega
          rw [if_neg (not_or.mpr ⟨bad,sz⟩),if_neg ne,if_pos room,storeBound value.toNat len pos (by omega)]
          rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
        · have sz : len-pos ≤ BitVec.ofNat 64 (count value.toNat) := by
            change (len-pos).toNat ≤ _; rw [sub,toN]; omega
          rw [if_pos (Or.inr sz),if_neg room]

end Norito.Native.Diagnostics.PrefixWriteFaults
