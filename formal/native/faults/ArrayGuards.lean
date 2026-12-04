import Decisions

namespace Norito.Native.Diagnostics

def arrayScanWords : List Nat := [
  0xa9bf7bfd,0x910003fd,0xaa0003e9,0xd2800000,0x7100047f,0x52800028,0x9a881508,0x7100007f,
  0x5280012a,0x9a88014a,0xeb01004d,0x540001c3,0xf940052b,0xaa0003e8,0xeb0b005f,0x540000e8,
  0xf940048c,0x9aca09a8,0xeb08019f,0x54000149,0xd2800000,0xd2800008,0xaa0803e1,0xa8c17bfd,
  0xd65f03c0,0xaa0003e8,0xaa0803e1,0xa8c17bfd,0xd65f03c0,0x9bca7d88,0xb50010a8,0x9b0a7d88,
  0xab010108,0x54001182,0xf940012d,0xf9400089,0x7100047f,0x54000508,0xf100055f,0x54000480,
  0x8b0d014e,0xd10009ce,0xaa0103ef,0xeb0801ff,0x54000422,0xd2800010,0xaa0a03f1,0xaa0e03e0,
  0x8b1101e2,0xd1000842,0xeb0f005f,0x540007c3,0xeb0b005f,0x54000642,0xd378de10,0x386f6802,
  0xaa020210,0xd1000400,0xd1000631,0xf100063f,0x54fffe81,0xf100061f,0x54fffac1,0xab0a01ef,
  0x54fffd63]

def arrayCopyWords : List Nat := [
  0xeb08003f,0x54fff903,0xb40002cc,0xd280000e,0x8b0a01ad,0xd100042f,0x52800020,0x9bca7dd0,
  0xb5000510,0x910005f0,0xeb01021f,0x540005e3,0x8b0f0151,0xeb10023f,0x540006c3,0xeb0b023f,
  0x540007c2,0x386f69b0,0x382e6930,0x910005ce,0x8b0a01ef,0xeb0e019f,0x54fffe21,0x17ffffb4,
  0x52800020,0xaa0803e1,0xa8c17bfd,0xd65f03c0]


/-- The only gap between these two code intervals is the verified ten-word
overflow renderer. All code following the output loop consists of renderers. -/
def arrayRoutes (pc : Nat) (scan copy : List Nat) : Option (List Nat) := do
  guard (scan == arrayScanWords && copy == arrayCopyWords)
  let hi (start w r : Nat) : Option Nat := do
    guard (w &&& 0xff00001f == 0xb5000000 + r)
    relative start (bits w 5 19) 19 4
  let (.lo, next) ← bcond (pc+256) scan[64]! | none
  guard (next == pc+172)
  let (.hs, headerBounds) ← bcond (pc+212) scan[53]! | none
  let (.lo, headerAdd) ← bcond (pc+204) scan[51]! | none
  let copyHigh ← hi (pc+332) copy[8]! 16
  let (.lo, copyBase) ← bcond (pc+344) copy[11]! | none
  let (.lo, copyEnd) ← bcond (pc+356) copy[14]! | none
  let (.hs, copyBounds) ← bcond (pc+364) copy[16]! | none
  let totalHigh ← hi (pc+120) scan[30]! 8
  let (.hs, totalAdd) ← bcond (pc+132) scan[33]! | none
  return [pc+260,headerBounds,headerAdd,copyHigh,copyBase,copyEnd,copyBounds,totalHigh,totalAdd]

/-- W3 tags 0 and 1 select the fixed and compact layouts. All remaining tags
select a single byte. Only the three source layout tags are required by the ABI. -/
def strideOf (layout : BitVec 32) : Word :=
  if layout = 0 then 9 else if layout = 1 then 2 else 1

theorem stridePositive (layout : BitVec 32) : 0 < (strideOf layout).toNat := by
  unfold strideOf
  repeat' split
  all_goals decide

def arrayDomain (cursor stop size count stride : Word) : Prop :=
  cursor ≤ stop ∧ stop ≤ size ∧ count.toNat ≤ (stop.toNat-cursor.toNat)/stride.toNat

/-- The scanning loop initializes X15 with the source cursor. The output loop
uses a one-byte lag and initializes X15 with cursor−1, even for cursor zero.
Both actual backedges advance by X10 (stride). -/
def arrayRegister (start stride : Word) : Nat → Word
  | 0 => start
  | i+1 => arrayRegister start stride i + stride

theorem registerFormula (start stride : Word) (i : Nat) :
    arrayRegister start stride i = start + BitVec.ofNat 64 (i*stride.toNat) := by
  induction i with
  | zero => simp [arrayRegister]
  | succ i ih =>
    rw [arrayRegister,ih,Nat.succ_mul,BitVec.ofNat_add]
    simp [BitVec.add_assoc]

theorem lagFormula (start stride : Word) (i : Nat) :
    arrayRegister (start-1) stride i = arrayRegister start stride i - 1 := by
  rw [registerFormula,registerFormula,BitVec.sub_add_comm]

theorem positionNat (start stride : Word) (i : Nat) (h : start.toNat+i*stride.toNat < 2^64) :
    (arrayRegister start stride i).toNat = start.toNat+i*stride.toNat := by
  rw [registerFormula,BitVec.toNat_add]
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i*stride.toNat < 2^64),Nat.mod_eq_of_lt h]

/-- The end-of-headers comparison can return None for a non-canonical header.
No contents of the source bytes are assumed: the bounds cover every header
iteration, including the one whose value is rejected. -/
def arrayGuardFails (a end_ extent count stride : Word) : Prop :=
  arrayDomain a end_ extent count stride ∧
    ((count.toNat*stride.toNat)/2^64 ≠ 0 ∨
     arrayRegister a stride count.toNat < a ∨
     ∃ i < count.toNat,
       let pos := arrayRegister a stride i
       let lag := arrayRegister (a-1) stride i
       (pos+stride < pos ∨ (i*stride.toNat)/2^64 ≠ 0 ∨
        lag+1 < a ∨ stride+lag < lag+1 ∨ extent ≤ stride+lag ∨
        ∃ r : Word, 2 ≤ r.toNat ∧ r.toNat ≤ stride.toNat ∧
          (pos+r-2 < pos ∨ extent ≤ pos+r-2)))

theorem arrayFromEntry (a end_ extent count : Word) (layout : BitVec 32) :
    ¬ arrayGuardFails a end_ extent count (strideOf layout) := by
  let s := strideOf layout
  change ¬ arrayGuardFails a end_ extent count s
  rintro ⟨⟨order,range,budget⟩,fail⟩
  change a.toNat ≤ end_.toNat at order
  change end_.toNat ≤ extent.toNat at range
  have cap := extent.isLt
  have positive : 0 < s.toNat := stridePositive layout
  have product := Nat.mul_le_of_le_div _ _ _ budget
  have total : a.toNat + count.toNat*s.toNat ≤ end_.toNat := by omega
  have finish := positionNat a s count.toNat (by omega)
  rcases fail with high | sum | ⟨i,idx,fail⟩
  · exact high (Nat.div_eq_of_lt (by omega))
  · change (arrayRegister a s count.toNat).toNat < a.toNat at sum
    omega
  · dsimp only at fail
    have next := Nat.mul_le_mul_right s.toNat (Nat.succ_le_of_lt idx)
    rw [Nat.succ_mul] at next
    have base := positionNat a s i (by omega)
    have ahead := positionNat a s (i+1) (by rw [Nat.succ_mul]; omega)
    rw [arrayRegister,Nat.succ_mul] at ahead
    rw [lagFormula,BitVec.sub_add_cancel] at fail
    let pos := arrayRegister a s i
    have index : s + (pos-1) = pos+s-1 := by rw [BitVec.add_comm,BitVec.sub_add_comm]
    have finalIx : (s+(pos-1)).toNat = pos.toNat+s.toNat-1 := by
      rw [index,BitVec.toNat_sub_of_le (by change 1 ≤ (pos+s).toNat; dsimp [pos]; omega)]
      change (pos+s).toNat-1 = pos.toNat+s.toNat-1
      dsimp [pos]; omega
    change pos+s < pos ∨ _ ≠ 0 ∨ pos < a ∨ s+(pos-1) < pos ∨ extent ≤ s+(pos-1) ∨ _ at fail
    change pos.toNat = _ at base
    change (pos+s).toNat = _ at ahead
    rcases fail with overflow | high | offset | tail | bounds | ⟨r,rlo,rhi,err⟩
    · change (pos+s).toNat < pos.toNat at overflow; omega
    · exact high (Nat.div_eq_of_lt (by omega))
    · change pos.toNat < a.toNat at offset; omega
    · change (s+(pos-1)).toNat < pos.toNat at tail; omega
    · change extent.toNat ≤ (s+(pos-1)).toNat at bounds; omega
    · have sumFits : (pos+r).toNat = pos.toNat+r.toNat := by
        rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
      have k : (pos+r-2).toNat = pos.toNat+r.toNat-2 := by
        rw [BitVec.toNat_sub_of_le (by change 2 ≤ (pos+r).toNat; omega)]
        change (pos+r).toNat-2 = _; omega
      change (pos+r-2).toNat < pos.toNat ∨ extent.toNat ≤ (pos+r-2).toNat at err
      omega

def writeOuterWords : List Nat := [
  0xa9bb67fa,0xa9015ff8,0xa90257f6,0xa9034ff4,0xa9047bfd,0x910103fd,0xf9400408,0x7100045f,
  0x52800029,0x9a891529,0x7100005f,0x5280012a,0x9a890149,0xeb01010b,0x540000a3,0xf940046a,
  0x9ac9096b,0xeb0b015f,0x54000129,0xd2800000,0xd2800001,0xa9447bfd,0xa9434ff4,0xa94257f6,
  0xa9415ff8,0xa8c567fa,0xd65f03c0,0xf940000c,0xf940006b,0xd100052d,0x7100085f,0x54000f62,
  0xd280000e,0xd1000d2f,0xd1000930,0x927ae611,0xb2400222,0x927d0a03,0x927df204,0xb2400085,
  0x8b0c0020,0x91008406,0x91000587,0xcb0403f3,0xd1000514,0xcb0803f5,0x52800020,0x6f00e400,
  0x52800816,0xeb01011f,0x9a813117,0xcb170298,0xeb0f031f,0x9a8f3318,0xaa3703f9,0x8b190119,
  0xeb0f033f,0x9a8f3339,0xeb0a01df,0x54fffb40,0xeb01011a,0x54000143,0xeb1a01bf,0x54000108,
  0x38216980,0xf10005bf,0x54000860,0xf100221f,0x540001a2,0x52800038,0x14000039,0xeb01011f,
  0x54000e09,0x38216980,0xf10005bf,0x54000740,0x91000739,0xf101073f,0x540000e2,0x52800039,
  0x14000010,0xf101021f,0x54000322,0xd2800019,0x14000022,0xf240173a,0x9a9a02da,0xcb1a0339,
  0x91000739,0xaa3803f8,0x8b1a0318,0xaa0603fa,0xad3f0340,0xac820340,0xb1010318,0x54ffffa1,
  0xcb1901b8,0x8b19019a,0x8b1902b9,0x8b170337,0xb4000a97,0x38216b5f,0x9100075a,0x910006f7,
  0xf1000718,0x54ffff61,0x1400001b,0xaa0603f7,0xaa1103f8,0xad3f02e0,0xac8202e0,0xf1010318,
  0x54ffffa1,0xeb11021f,0x54000260,0xaa1103f9,0xaa0203f8,0xb4000143,0x8b1900f7,0x8b190278,
  0xfc216ae0,0x910022f7,0xb1002318,0x54ffffa1,0xaa0503f8,0xeb04021f,0x540000e0,0xcb1801b7,
  0x8b180198,0x38216b1f,0x91000718,0xf10006f7,0x54ffffa1,0xab090021,0x54000782,0xb40008a1,
  0xd1000437,0xeb0802ff,0x54000982,0x386e6978,0x38376998,0x8b0900c6,0xb10005ce,0x54fff443]

def writeDenseWords : List Nat := [
  0xb40002ea,0x8b0d018c,0x52800020,0xab01012d,0x54000482,0xb40005ad,0x8b01012d,0xd10005ad,
  0xeb0801bf,0x54000662,0x8b09002d,0x3840156e,0x3821698e,0xaa0d03e1,0xf100054a,0x54fffe81,
  0xaa0d03e1,0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0xa8c567fa,0xd65f03c0,0x52800020,
  0xa9447bfd,0xa9434ff4,0xa94257f6,0xa9415ff8,0xa8c567fa,0xd65f03c0]


def writeRoutes (pc : Nat) (body dense : List Nat) : Option (List Nat) := do
  guard (body == writeOuterWords && dense == writeDenseWords)
  let zero (at_ w r : Nat) : Option Nat := do
    guard (w &&& 0xff00001f == 0xb4000000 + r)
    relative at_ (bits w 5 19) 19 4
  let (.lo, again) ← bcond (pc+572) body[143]! | none
  let (.ls, putFirst) ← bcond (pc+288) body[72]! | none
  let putRest ← zero (pc+400) body[100]! 23
  let (.hs, wrap) ← bcond (pc+536) body[134]! | none
  let (.hs, wrapDense) ← bcond (pc+632) dense[4]! | none
  let under ← zero (pc+540) body[135]! 1
  let underDense ← zero (pc+636) dense[5]! 13
  let (.hs, bounds) ← bcond (pc+552) body[138]! | none
  let (.hs, boundsDense) ← bcond (pc+652) dense[9]! | none
  guard (again == pc+196 && putFirst == putRest && wrap == wrapDense && under == underDense && bounds == boundsDense)
  return [pc+576,putFirst,wrap,under,bounds]

/-- The checked writer's only path to either cold put_le bounds edge requires
a failed extent test. On an admitted iteration the compact header is one byte
and the fixed header is eight bytes. The dense path skips the header. -/
def writeArrayFails (a extent count stride : Word) : Prop :=
  arrayDomain a extent extent count stride ∧
    ∃ i < count.toNat,
      let pos := arrayRegister a stride i
      let next := pos+stride
      ((1 < stride.toNat ∧ (extent < pos ∨ extent.toNat-pos.toNat < stride.toNat-1)) ∨
       next < pos ∨ next = 0 ∨ extent ≤ next-1 ∨ (BitVec.ofNat 64 i)+1 < BitVec.ofNat 64 i)

theorem writeArrayFromEntry (a extent count : Word) (layout : BitVec 32) :
    ¬ writeArrayFails a extent count (strideOf layout) := by
  let s := strideOf layout
  change ¬ writeArrayFails a extent count s
  rintro ⟨⟨order,_,budget⟩,i,idx,fail⟩
  dsimp only at fail
  change a.toNat ≤ extent.toNat at order
  have cap := extent.isLt
  have elements := count.isLt
  have positive := stridePositive layout
  change 0 < s.toNat at positive
  have next := Nat.mul_le_mul_right s.toNat (Nat.succ_le_of_lt idx)
  rw [Nat.succ_mul] at next
  have total := Nat.mul_le_of_le_div _ _ _ budget
  let pos := arrayRegister a s i
  have base : pos.toNat = a.toNat+i*s.toNat := positionNat _ _ _ (by omega)
  have ahead : (pos+s).toNat = pos.toNat+s.toNat := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have last : (pos+s-1).toNat = pos.toNat+s.toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by change 1 ≤ (pos+s).toNat; omega)]
    change (pos+s).toNat-1 = _; omega
  change ((_ ∧ (extent < pos ∨ _)) ∨ pos+s < pos ∨ pos+s = 0 ∨ extent ≤ pos+s-1 ∨ _) at fail
  rcases fail with ⟨_,larger|short⟩ | overflow | zero | bounds | inc
  · change extent.toNat < pos.toNat at larger; omega
  · change extent.toNat-pos.toNat < s.toNat-1 at short; omega
  · change (pos+s).toNat < pos.toNat at overflow; omega
  · rw [zero] at ahead; change 0 = _ at ahead; omega
  · change extent.toNat ≤ (pos+s-1).toNat at bounds; omega
  · change ((BitVec.ofNat 64 i)+1).toNat < (BitVec.ofNat 64 i).toNat at inc
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)] at inc
    simp at inc
    omega

end Norito.Native.Diagnostics
