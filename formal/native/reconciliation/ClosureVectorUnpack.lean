import ClosureVectorNumber

/-! The A64 path from raw half, single or double fields to the exact
    rational value used for integer conversion. AHP is cleared by
    FPUnpack__1 and FPUnpackBase passes isbfloat16 = false. -/
namespace NiuePay.ClosureVectorUnpack
open NiuePay.ClosureVectorNumber
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 128

structure Format where
  frac : Nat
  exponent : Nat
  bias : Nat
  half : Bool

def format (w : Nat) : Format :=
  if w = 16 then ⟨10,5,15,true⟩
  else if w = 32 then ⟨23,8,127,false⟩
  else ⟨52,11,1023,false⟩

structure Raw where
  negative : Bool
  exp : Nat
  fraction : Nat

def sailSlice (x off size : Nat) := (x / 2^off) % 2^size
def cSlice (x off size : Nat) := (x >>> off) &&& (2^size-1)

theorem sliced (x off size : Nat) : cSlice x off size = sailSlice x off size := by
  rw [cSlice,sailSlice,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

def fields (slice : Nat → Nat → Nat → Nat) (f : Format) (x : Nat) : Raw :=
  ⟨slice x (f.frac + f.exponent) 1 == 1,
   slice x f.frac f.exponent, slice x 0 f.frac⟩

theorem extracted (f : Format) (x : Nat) : fields cSlice f x = fields sailSlice f x := by
  simp only [fields,sliced]

theorem indices (w : Nat) (ok : w = 16 ∨ w = 32 ∨ w = 64) :
    let f := format w
    f.frac + f.exponent = w - 1 ∧ 0 < f.frac ∧ 0 < f.exponent ∧
      f.frac < 64 ∧ f.exponent < 64 ∧ w - 1 < 64 := by
  rcases ok with rfl | rfl | rfl <;> decide

/-- A direct fraction for a normal or subnormal value. -/
def significand (normal : Bool) (k raw : Nat) (e : Int) : Magnitude :=
  ⟨(2^e.toNat)*((if normal then 2^k else 0)+raw),
    (2^(-e).toNat)*2^k,Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))⟩

def whole (n : Nat) : Magnitude := ⟨n,1,by decide⟩

def product (x y : Magnitude) : Magnitude :=
  ⟨x.num*y.num,x.den*y.den,Nat.mul_pos x.positive y.positive⟩

def plus (x y : Magnitude) : Magnitude :=
  ⟨x.num*y.den + x.den*y.num,x.den*y.den,Nat.mul_pos x.positive y.positive⟩

theorem powerPositive (k : Nat) : power k > 0 := by rw [powers]; exact Nat.pow_pos (by decide)

def two (e : Int) : Magnitude :=
  if e < 0 then ⟨1,power (-e).toNat,powerPositive _⟩
  else whole (power e.toNat)

theorem inversion (e : Int) :
    two e = ⟨2^e.toNat,2^(-e).toNat,Nat.pow_pos (by decide)⟩ := by
  unfold two
  split
  · simp [show e.toNat = 0 by omega,powers]
  · simp [show (-e).toNat = 0 by omega,powers,whole]

/-- Calls to real_power, to_real, mult_real and add_real. -/
def calculated (normal : Bool) (k raw : Nat) (e : Int) : Magnitude :=
  let part := product (whole raw) (two (-(k:Int)))
  product (two e) (if normal then plus (whole 1) part else part)

theorem normalized (normal : Bool) (k raw : Nat) (e : Int) :
    calculated normal k raw e = significand normal k raw e := by
  cases normal <;>
    simp [calculated,inversion,whole,product,plus,significand,show (-(k:Int)).toNat = 0 by omega]

structure Control where
  alt : Bool
  ah : Bool
  fiz : Bool
  fz : Bool
  fz16 : Bool

def control (fpcr : BitVec 64) (alt : Bool) : Control :=
  ⟨alt,fpcr.getLsbD 1,fpcr.getLsbD 0,fpcr.getLsbD 24,fpcr.getLsbD 19⟩

inductive Class where
  | zero | denormal | finite | infinity | sNaN | qNaN
  deriving DecidableEq

structure Datum where
  kind : Class
  value : Magnitude
  denormFlag : Bool

def special (f : Format) (x : Raw) (infinityExponent : Nat) : Datum :=
  if x.fraction = 0 then ⟨.infinity,whole (2^infinityExponent),false⟩
  else ⟨if sailSlice x.fraction (f.frac-1) 1 = 1 then .qNaN else .sNaN,whole 0,false⟩

def sail (f : Format) (x : Raw) (c : Control) (k : Nat) : Datum :=
  let finite := fun normal e => significand normal f.frac x.fraction e
  let flush := c.fz && !(c.alt && c.ah)
  if x.exp = 0 then
    if x.fraction = 0 then ⟨.zero,whole 0,false⟩
    else if (if f.half then c.fz16 else flush || (c.alt && c.fiz)) then
      ⟨.zero,whole 0,!f.half && flush⟩
    else ⟨.denormal,finite false (1-(f.bias:Int)),false⟩
  else if x.exp = 2^f.exponent-1 then special f x k
  else ⟨.finite,finite true ((x.exp:Int)-f.bias),false⟩

def nonzero (f : Format) (x : Raw) (k : Nat) : Datum :=
  if x.exp = 2^f.exponent-1 then
    if x.fraction = 0 then ⟨.infinity,two k,false⟩
    else ⟨if cSlice x.fraction (f.frac-1) 1 = 1 then .qNaN else .sNaN,whole 0,false⟩
  else ⟨.finite,calculated true f.frac x.fraction ((x.exp:Int)-f.bias),false⟩

def emitted (f : Format) (x : Raw) (c : Control) (k : Nat) : Datum :=
  let fpexc := !(c.alt && c.ah)
  let fz := c.fz && !(c.alt && c.ah)
  let fiz := c.alt && c.fiz
  let denorm : Datum := ⟨.denormal,calculated false f.frac x.fraction (1-(f.bias:Int)),false⟩
  if f.half then
    if x.exp = 0 then
      if x.fraction == 0 || c.fz16 then ⟨.zero,whole 0,false⟩ else denorm
    else nonzero f x k
  else if x.exp = 0 then
    if x.fraction = 0 then ⟨.zero,whole 0,false⟩
    else if fz || fiz then ⟨.zero,whole 0,fz && fpexc⟩ else denorm
  else nonzero f x k

theorem nonzeroEq (f : Format) (x : Raw) (k : Nat) :
    nonzero f x k =
    if x.exp = 2^f.exponent-1 then special f x k else
      ⟨.finite,significand true f.frac x.fraction ((x.exp:Int)-f.bias),false⟩ := by
  simp [nonzero,special,sliced,normalized,two,powers,show ¬(k:Int) < 0 by omega]

theorem unpack (f : Format) (x : Raw) (c : Control) (k : Nat) :
    emitted f x c k = sail f x c k := by
  by_cases exp : x.exp = 0
  · by_cases frac : x.fraction = 0 <;> cases h : f.half <;>
      simp [emitted,sail,exp,frac,h,normalized]
  · cases h : f.half <;> simp [emitted,sail,h,exp,nonzeroEq]

#print axioms sliced
#print axioms extracted
#print axioms indices
#print axioms powerPositive
#print axioms inversion
#print axioms normalized
#print axioms nonzeroEq
#print axioms unpack
end NiuePay.ClosureVectorUnpack
