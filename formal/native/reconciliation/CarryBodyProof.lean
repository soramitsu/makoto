import CarryBody

namespace NiuePay.CarryBody
open SailAddition (addWithCarry signedValue sign)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem signed (k a : Nat) (fit : a < 2^(k+1)) :
    (BitVec.ofNat (k+1) a).toInt = signedValue (2^k) a := by
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
    signedValue,Nat.pow_succ]
  split <;> split <;> omega

private theorem carryValue (c : Bool) (σ : Args) (one : σ.carry ≤ 1) :
    eval σ (carryArg c) = .integer σ.carry := by
  cases c
  · rfl
  · rcases σ with ⟨w,x,y,ci⟩
    change ci ≤ 1 at one
    rcases (show ci = 0 ∨ ci = 1 by omega) with rfl | rfl <;> rfl

private theorem evalHigh (c : Bool) (σ : Args) :
    eval σ (high c) = .integer ((σ.width : Int) - 1) := by cases c <;> rfl

private theorem raw (c : Bool) (σ : Args) (one : σ.carry ≤ 1) :
    eval σ (unsignedSum c) = .integer (σ.x + σ.y + σ.carry : Nat) := by
  simp only [unsignedSum,eval,carryValue c σ one,Value.toUnsigned,Value.arith,Int.natCast_add]

private theorem evalResult (c : Bool) (σ : Args) (one : σ.carry ≤ 1) :
    eval σ (result c) = .bits σ.width ((σ.x + σ.y + σ.carry) % 2^σ.width) := by
  have con (i : Int) : eval σ (constant c i) = .integer i := by cases c <;> rfl
  simp [result,eval,evalHigh,con,raw c σ one,Value.arith,Value.getSlice,-Int.natCast_add]

private def joined (c : Bool) (a b : Value) :=
  if c then Value.shlOr 1 a b else Value.append a b

private theorem evalJoin (c : Bool) (σ : Args) (a b : Expr) :
    eval σ (pack c a b) = joined c (eval σ a) (eval σ b) := by cases c <;> rfl

private def flags (c n z noCarry noOverflow : Bool) :=
  let bit := if c then Value.fixed else Value.bits 1
  let negative := if c then Value.update0 (.fixed 0) (.bits 1 n.toNat) else .bits 1 n.toNat
  let zero := Value.choose (.flag z) (bit 1) (bit 0)
  let cy := Value.choose (.flag noCarry) (bit 0) (bit 1)
  let ov := Value.choose (.flag noOverflow) (bit 0) (bit 1)
  joined c (joined c (joined c negative zero) cy) ov

private def code (n z noCarry noOverflow : Bool) :=
  (if n then 8 else 0) + (if z then 4 else 0) +
    (if noCarry then 0 else 2) + (if noOverflow then 0 else 1)

/-- Source concatenation and C's three 64-bit shift/OR operations,
including update_fbits at index 0, produce the same four bits. -/
theorem packing (c n z noCarry noOverflow : Bool) :
    let f := code n z noCarry noOverflow
    flags c n z noCarry noOverflow = (if c then .fixed f else .bits 4 f) ∧ f < 16 := by
  cases c <;> cases n <;> cases z <;> cases noCarry <;> cases noOverflow <;> decide +kernel

private theorem observedFlags (c : Bool) (k a b ci : Nat)
    (ha : a < 2^(k+1)) (hb : b < 2^(k+1)) (one : ci ≤ 1) :
    let σ : Args := ⟨k+1,a,b,ci⟩
    let sum := a+b+ci
    let r := sum % 2^(k+1)
    let v := signedValue (2^k) a + signedValue (2^k) b + (ci : Int)
    eval σ (form c).2 =
      flags c (decide (2^k ≤ r)) (decide (r = 0)) (decide (r = sum))
        (decide (signedValue (2^k) r = v)) := by
  let σ : Args := ⟨k+1,a,b,ci⟩
  have hr : (a+b+ci) % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have e : eval σ (signedSum c) =
      .integer (signedValue (2^k) a + signedValue (2^k) b + (ci : Int)) := by
    simp only [signedSum,eval,carryValue c σ one,Value.toSigned,Value.arith]
    simp only [σ,signed k a ha,signed k b hb]
  have rd := evalResult c σ one
  have hi := evalHigh c σ
  have u := raw c σ one
  have sh : (σ.width : Int) - 1 = k := by simp [σ]
  rw [sh] at hi
  dsimp only [σ] at rd hi u e ⊢
  cases c <;> simp only [form,evalJoin,eval,rd,hi,u,e,Bool.false_eq_true,if_false,if_true] <;>
    simp [flags,Value.access,Value.length,Value.zeros,Value.equal,
      Value.toUnsigned,Value.toSigned,signed k _ hr,sign _ _ hr,Int.natCast_inj,
      -Int.natCast_emod,-Int.natCast_add]

private theorem small (n z a b : Bool) : code n z a b < 16 :=
  (packing true n z a b).2

/-- Every pair of well-formed positive-width operands, including
overflow, carry-out, and a carry-in of one. -/
theorem arithmetic (c : Bool) (k a b ci : Nat)
    (ha : a < 2^(k+1)) (hb : b < 2^(k+1)) (one : ci ≤ 1) :
    output c ⟨k+1,a,b,ci⟩ (form c) = some (addWithCarry (k+1) a b ci) := by
  let σ : Args := ⟨k+1,a,b,ci⟩
  have r : eval σ (form c).1 = .bits (k+1) ((a+b+ci) % 2^(k+1)) := evalResult c σ one
  have f := observedFlags c k a b ci ha hb one
  unfold output
  rw [r,f]
  rw [(packing c _ _ _ _).1]
  cases c <;> simp [small] <;> simp [addWithCarry,code] <;> rfl

#print axioms signed
#print axioms packing
#print axioms arithmetic
end NiuePay.CarryBody
