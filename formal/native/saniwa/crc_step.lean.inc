let t : BitVec 64 → BitVec 64 := fun k =>
  if k == 15 then 3131865515489829432 else
  if k == 14 then 6263731030979658865 else
  if k == 13 then 15006518869663149738 else
  if k == 12 then 12527462061959317731 else
  if k == 11 then 5746791986423309721 else
  if k == 10 then 3628518000046490576 else
  if k == 9 then 13040162471224305931 else
  if k == 8 then 14514072000185962306 else
  if k == 7 then 16292555063049989498 else
  if k == 6 then 11493583972846619443 else
  if k == 5 then 1814259000023245288 else
  if k == 4 then 7257036000092981153 else
  if k == 3 then 9704381199536204507 else
  if k == 2 then 18102010278767414418 else
  if k == 1 then 9051005139383707209 else 0
let typed := x1.setWidth 32 == (x1.setWidth 8).setWidth 32
let src := ~~~x0 ^^^ (x1.setWidth 8).setWidth 64
let srcMid := (src >>> (4 : BitVec 64)) ^^^ t (src &&& 15)
let srcOk := typed && decide (src &&& 15 < 16) && decide (srcMid &&& 15 < 16)
let srcRet := ~~~((srcMid >>> (4 : BitVec 64)) ^^^ t (srcMid &&& 15))
let wide := (x1.setWidth 32).setWidth 64
let k := (15 : BitVec 64) &&& ~~~(x0 ^^^ wide)
let nativeMid := t k ^^^ ((x0 ^^^ ~~~wide) >>> (4 : BitVec 64))
let nativeOk := typed && decide (k < 16) && decide (nativeMid &&& 15 < 16)
let nativeRet := t (nativeMid &&& 15) ^^^ ~~~(nativeMid >>> (4 : BitVec 64))
change ((!typed || srcOk) && (!srcOk || nativeOk &&
    ((if srcOk then srcRet else 0) == (if nativeOk then nativeRet else 0)))) = true
clear_value t
have mask (x : BitVec 64) : x &&& 15 < 16 := by
  apply BitVec.lt_def.mpr
  rw [BitVec.toNat_and]
  change x.toNat &&& (2^4-1) < 2^4
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
have mask' (x : BitVec 64) : 15 &&& x < 16 := by rw [BitVec.and_comm]; exact mask x
dsimp only [typed,srcOk,nativeOk,srcRet,nativeRet,srcMid,nativeMid,k,src,wide]
by_cases wellTyped : x1.setWidth 32 = (x1.setWidth 8).setWidth 32
· have widen (b : BitVec 8) : (b.setWidth 32).setWidth 64 = b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
      BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32), BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  simp only [wellTyped, widen, beq_self_eq_true, mask, mask', decide_true, Bool.and_true,
    Bool.not_true, Bool.false_or, if_true, ← BitVec.not_xor_right,
    BitVec.and_comm, BitVec.xor_comm]
· have untyped := beq_eq_false_iff_ne.mpr wellTyped
  simp only [untyped, Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_true]
