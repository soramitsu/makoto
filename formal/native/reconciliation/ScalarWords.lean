import ScalarValues
namespace NiuePay.Scalar
open ExecutionOperands
set_option autoImplicit false

variable {l h m k w v : Nat}

def field (e : Inputs) (offset width : Nat) (ok : 0 < width ∧ offset+width ≤ 32) :
    W width :=
  let f : Field := ⟨offset,width,ok.1,ok.2⟩
  ⟨slice f e.word,some (BitVec.ofNat width (selected f e.word)),by
    rw [selected_eq,BitVec.ofNat_toNat]; simp [f]⟩

def bits (w n : Nat) (ok : n < 2^w) : W w :=
  ⟨BitVec.ofNat w n,some ⟨n,ok⟩,by
    congr 1; apply BitVec.eq_of_toNat_eq; exact (Nat.mod_eq_of_lt ok).symm⟩

def join (x : W w) (y : W v) (ok : v < 64 ∧ w+v ≤ 64) : W (w+v) :=
  binary x y (· ++ ·) (fun a b =>
    if v < 64 then some (BitVec.ofNat (w+v) (((a.toNat <<< v) ||| b.toNat) % 2^64))
    else none) (by
      have lim := Nat.lt_of_lt_of_le (x.src ++ y.src).isLt
        (Nat.pow_le_pow_right (n:=2) (by decide) ok.2)
      dsimp only
      rw [if_pos ok.1,← BitVec.toNat_append,Nat.mod_eq_of_lt lim,BitVec.ofNat_toNat]; simp)

def unsigned (x : W w) (ok : w ≤ 32) : N 0 (2^w-1) :=
  ⟨lift x BitVec.toNat (fun a => (machineField false w a.toNat).map Int.toNat)
    (by simp [field_eq false _ _ ok,sailField]),Nat.zero_le _,Nat.le_sub_one_of_lt x.src.isLt⟩

def packWord (x : W w) : Output :=
  lift x (fun a => .word w a.toNat) (fun a => some (.word w a.toNat)) rfl

def cut (x : W w) (start size : Nat) (ok : w ≤ 64 ∧ start+size ≤ w ∧ start < 64) :
    W size :=
  lift x (fun a => BitVec.ofNat size (a.toNat / 2^start))
    (fun a => some (BitVec.ofNat size (pack size (a.toNat >>> start))))
    (by dsimp only; rw [packed _ _ (by omega),Nat.shiftRight_eq_div_pow,BitVec.ofNat_toNat]; simp)

def subrange (x : W w) (top : Nat) (i : N l h) (ok : w ≤ 32 ∧ h ≤ top ∧ top < w) :
    N 0 (2^(top+1)-1) :=
  let z := binary x i.toTwin (fun a n => (a.toNat / 2^n) % 2^(top+1-n))
    (fun a n => if n ≤ top then some (pack (top+1-n) (a.toNat >>> n)) else none)
    (by
      have := i.upper
      dsimp only
      rw [if_pos (by omega),packed _ _ (by omega),Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat])
  ⟨z,Nat.zero_le _,Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (n:=2) (by decide) (Nat.sub_le _ _)))⟩

def bitAt (x : W w) (i : N l h) (ok : w ≤ 64 ∧ h < w) : W 1 :=
  binary x i.toTwin (fun a j => BitVec.ofNat 1 (a.toNat / 2^j))
    (fun a j => if j < 64 then some (BitVec.ofNat 1 ((a.toNat >>> j) &&& 1)) else none)
    (by
      have := i.upper
      dsimp only
      rw [if_pos (by omega),Nat.shiftRight_eq_div_pow]
      congr 1; apply BitVec.eq_of_toNat_eq
      have low (a : Nat) : a &&& 1 = a % 2 := Nat.and_two_pow_sub_one_eq_mod a 1
      rw [low,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
      exact Nat.mod_mod _ _)

def compl (x : W 1) : W 1 :=
  lift x (fun a => ~~~a) (fun a => some (BitVec.ofNat 1 (a.toNat ^^^ 1))) (by
    have h : ∀ a : BitVec 1, BitVec.ofNat 1 (a.toNat ^^^ 1) = ~~~a := by decide
    exact congrArg some (h _))

def bitXor (x y : W 1) : W 1 :=
  binary x y (· ^^^ ·) (fun a b => some (BitVec.ofNat 1 (a.toNat ^^^ b.toNat))) (by
    dsimp only; rw [← BitVec.toNat_xor,BitVec.ofNat_toNat]; simp)

def bitAdd (x : W w) (n : Nat) (ok : 0 < w ∧ w < 64 ∧ n < 2^w) : W w :=
  lift x (fun a => a + BitVec.ofNat w n)
    (fun a => some (BitVec.ofNat w ((a.toNat+n) &&& (2^w-1)))) (by
      dsimp only
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.and_two_pow_sub_one_eq_mod,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok.2.2,Nat.mod_mod])

def extend (x : W w) (v : Nat) (ok : w ≤ v) : W v :=
  lift x (BitVec.setWidth v) (fun a => if w ≤ v then some (BitVec.ofNat v a.toNat) else none) (by
    dsimp only
    rw [if_pos ok]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat])

/-- The GMP loop sets bits in descending order, starting at v-1. -/
def setHigh (w x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => setHigh w (x ||| (1 <<< (w+n))) n

theorem carryMask (x a n : Nat) : setHigh w (x ||| a) n = (setHigh w x n ||| a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [setHigh,setHigh,Nat.or_assoc,Nat.or_comm a,← Nat.or_assoc,ih]

theorem fillHigh (x : BitVec w) (n : Nat) :
    setHigh w x.toNat n = x.toNat + (2^(w+n) - 2^w) := by
  induction n with
  | zero => simp [setHigh]
  | succ n ih =>
    have enough := Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ w+n by omega)
    have bound : x.toNat + (2^(w+n) - 2^w) < 2^(w+n) := by have := x.isLt; omega
    rw [setHigh,carryMask,ih,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt bound,
        Nat.shiftLeft_eq,Nat.one_mul,← Nat.add_assoc w n 1,Nat.pow_succ]
    omega

def sign (x : W w) (v : Nat) (ok : 0 < w ∧ w ≤ v) : W v :=
  lift x (BitVec.signExtend v)
    (fun a => if 0 < w ∧ w ≤ v then some (BitVec.ofNat v
      (if a.toNat.testBit (w-1) then setHigh w a.toNat (v-w) else a.toNat)) else none) (by
      have small := Nat.lt_of_lt_of_le x.src.isLt
        (Nat.pow_le_pow_right (n:=2) (by decide) ok.2)
      have signbit : x.src.msb = x.src.toNat.testBit (w-1) := by
        rw [BitVec.msb_eq_getLsbD_last]; rfl
      dsimp only
      rw [if_pos ok,fillHigh,show w+(v-w) = v by omega,← signbit]
      congr 1
      have val := BitVec.toNat_signExtend (v:=v) x.src
      rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small] at val
      rw [show (if x.src.msb then x.src.toNat + (2^v-2^w) else x.src.toNat) =
          (x.src.signExtend v).toNat by rw [val]; cases x.src.msb <;> simp,BitVec.ofNat_toNat]
      simp)

def logical (x : W w) (n : N l h) (ok : h < w ∧ w ≤ 64) : W w :=
  binary x n.toTwin (· <<< ·)
    (fun a k => if k < w then some (BitVec.ofNat w ((a.toNat <<< k) % 2^w)) else none)
    (by
      have := n.upper
      dsimp only
      rw [if_pos (by omega),← BitVec.toNat_shiftLeft,BitVec.ofNat_toNat]; simp)

def fill (x : W w) (size : N l h) (ok : w ≤ l ∧ h ≤ 64) : Output :=
  binary x size.toTwin (fun a n => .word n (a.setWidth n).toNat)
    (fun a n => if w ≤ n ∧ n ≤ 64 then some (.word n a.toNat) else none) (by
      have := size.lower
      have := size.upper
      dsimp only
      rw [if_pos (by omega),BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.src.isLt
           (Nat.pow_le_pow_right (n:=2) (by decide) (by omega)))])

def replicateBits (w value : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (replicateBits w value n <<< w) ||| value

theorem repeated (x : BitVec w) (n : Nat) :
    replicateBits w x.toNat n = (x.replicate n).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicateBits,ih,BitVec.replicate_succ',BitVec.toNat_cast,BitVec.toNat_append]

def copies (x : W w) (count : N l h) (ok : w*h ≤ 128) : Output :=
  binary x count.toTwin (fun a n => .word (w*n) (a.replicate n).toNat)
    (fun a n => if w*n ≤ 128 then some (.word (w*n) (replicateBits w a.toNat n)) else none)
    (by dsimp only; rw [if_pos (Nat.le_trans (Nat.mul_le_mul_left w count.upper) ok), repeated])

def twice (x : W w) : W (w*2) :=
  lift x (fun a => a.replicate 2) (fun a => some (BitVec.ofNat (w*2) (replicateBits w a.toNat 2)))
    (by dsimp only; rw [repeated,BitVec.ofNat_toNat]; simp)

def simdRead (e : Inputs) (op : W 1) (cmode : W 4) (arg : W 8) : W 64 :=
  ⟨e.simd op.src cmode.src arg.src,do
    let mode ← cmode.dst
    let code ← op.dst
    let bits ← arg.dst
    return e.simd code mode bits,by rw [cmode.agreement,op.agreement,arg.agreement]; rfl⟩

def inIT (e : Inputs) : Twin Bool :=
  let low := cut (literal e.it) 0 4 (by decide)
  conj (literal e.t32) (compareNat false (unsigned low (by decide)) (num 0))

#print axioms field
#print axioms join
#print axioms unsigned
#print axioms cut
#print axioms subrange
#print axioms bitAt
#print axioms compl
#print axioms bitXor
#print axioms bitAdd
#print axioms extend
#print axioms carryMask
#print axioms fillHigh
#print axioms sign
#print axioms logical
#print axioms fill
#print axioms repeated
#print axioms copies
#print axioms twice
#print axioms simdRead
#print axioms inIT
end NiuePay.Scalar
