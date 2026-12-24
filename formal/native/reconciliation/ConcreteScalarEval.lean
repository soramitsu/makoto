import ConcreteScalarMachine

namespace NiuePay.ConcreteScalar

def boolean (b : Bool) : Value := num (if b then 1 else 0)

inductive Unary where
  | sign | unsign | bit | invert | negateBool | abs | zeros

def unary (a : Words) (op : Unary) (x : Value) : Value :=
  match op with
  | .sign => num (a.signed x.w x.v)
  | .unsign => num x.v
  | .bit => bits a 1 x.v
  | .invert => { v := a.inv x.w x.v, w := x.w }
  | .negateBool => boolean (!x.truth)
  | .abs => num x.v.natAbs
  | .zeros => bits a x.u 0

inductive Binary where
  | plus | sub | mul | div | mod | quot | shl | shr | smaller | larger
  | eq | ne | lt | le | ge | conj | disj | cat | band | bor | bxor
  | sx | zx | repeatBit

def binary (a : Words) (op : Binary) (x y : Value) : Value :=
  match op with
  | .plus =>
    if x.w = 0 then num (x.v + y.v) else { v := a.add x.w x.v y.v, w := x.w }
  | .sub => num (x.v - y.v)
  | .mul => num (x.v * y.v)
  | .div => num (x.v / y.v)
  | .mod => num (x.v % y.v)
  | .quot => num (x.v.tdiv y.v)
  | .shl => num (x.v <<< y.u)
  | .shr => num (x.v >>> y.u)
  | .smaller => num (min x.v y.v)
  | .larger => num (max x.v y.v)
  | .eq => boolean (x.v == y.v)
  | .ne => boolean (x.v != y.v)
  | .lt => boolean (x.v < y.v)
  | .le => boolean (x.v ≤ y.v)
  | .ge => boolean (x.v ≥ y.v)
  | .conj => boolean (x.truth && y.truth)
  | .disj => boolean (x.truth || y.truth)
  | .cat =>
    let suffix := if y.w = 0 then 2 else y.w
    { v := a.cat x.w suffix x.v y.v, w := x.w + suffix }
  | .band => { v := a.band x.w x.v y.v, w := x.w }
  | .bor => { v := a.bor x.w x.v y.v, w := x.w }
  | .bxor => { v := a.bxor x.w x.v y.v, w := x.w }
  | .sx => bits a y.u (a.signed x.w x.v)
  | .zx => bits a y.u x.v
  | .repeatBit => bits a y.u (if x.truth then -1 else 0)

def slice (a : Words) (x hi lo : Value) : Value :=
  let w := hi.u + 1 - lo.u
  { v := a.slice lo.u w x.v, w }

def insert (a : Words) (x hi lo y : Value) : Value :=
  -- An untyped zero carry is the 32-bit initial accumulator of A32 RBIT.
  let w := if x.w = 0 then 32 else x.w
  let above := w - (hi.u + 1)
  let span := hi.u + 1 - lo.u
  let top := a.slice (hi.u+1) above x.v
  let both := a.cat above span top y.v
  { v := a.cat (above + span) lo.u both x.v, w }

def shift (a : Words) (x : Value) (op n carry : Nat) : Value :=
  let result : Int := match op with
    | 0 => a.lsl x.w x.v n
    | 1 => a.lsr x.w x.v n
    | 2 => a.asr x.w x.v n
    | 3 => a.ror x.w x.v n
    | _ => a.cat 1 (x.w-1) carry (a.lsr x.w x.v 1)
  bits a x.w result

def addCarry (a : Words) (x y c : Value) : Value :=
  let total := x.v + y.v + c.v
  let sum := bits a x.w total
  let overflow := a.signed x.w sum.v != a.signed x.w x.v + a.signed y.w y.v + c.v
  let negative := a.signed x.w sum.v < 0
  let code : Nat := (if negative then 8 else 0) + (if sum.v = 0 then 4 else 0) +
    (if total ≥ 2^x.w then 2 else 0) + (if overflow then 1 else 0)
  pair sum (bits a 4 code)

def saturation (a : Words) (signed report : Bool) (x : Value) (n w : Nat) : Value :=
  let low : Int := if signed then -(2^(n-1)) else 0
  let high : Int := (if signed then 2^(n-1) else 2^n) - 1
  let clipped := min high (max low x.v)
  let result := bits a w clipped
  if report then pair result (boolean (clipped != x.v)) else result

def condition (b : CBank) (code : Nat) : Bool :=
  let n := b (.flag .n) != 0
  let z := b (.flag .z) != 0
  let c := b (.flag .c) != 0
  let v := b (.flag .v) != 0
  let pos := match code/2 with
    | 0 => z
    | 1 => c
    | 2 => n
    | 3 => v
    | 4 => c && !z
    | 5 => n == v
    | 6 => n == v && !z
    | _ => true
  if code%2 = 1 ∧ code ≠ 15 then !pos else pos

def X (a : Words) (b : CBank) (i w : Nat) : Value :=
  bits a w (if i = 31 then 0 else ↑(b (.gpr i)))

def extendReg (a : Words) (b : CBank) (i ext sh w : Nat) : Value :=
  let n := min (8 <<< (ext%4)) (w-sh)
  let x := X a b i n
  let v := if ext < 4 then a.signed n x.v else x.v
  bits a w (v <<< sh)

def leadingZeros (x : Nat) (w : Nat) : Nat :=
  if x = 0 then w else w - (x.log2 + 1)

def ret (x : Value) : Result := { value := x }
def store (d : Dest) (x : Value) : Result := { store := some (d,x.v) }
def loadFlag (a : Words) (b : CBank) (f : Flag) : Result :=
  ret (bits a f.width (b (.flag f)))

inductive Helper where
  | zR_read | zX_read | zSP_read | zPC_read | zR_set | zX_set | zSP_set
  | zShift | zShiftReg | zROR | zExtendReg | zAddWithCarry | zConditionHolds
  | zIsZero | zIsZeroBit | zCountLeadingZeroBits | zCountLeadingSignBits
  | zBitCount | zBitReverse | zasl_Int | zRoundTowardsZero
  | zSignedSat | zUnsignedSat | zSignedSatQ | zZeroUnsignedSatQ
  | zSPESampleAddOpOther | require

def invoke (a : Words) (b : CBank) : Helper → List Value → Result
  | .require, [ok] => { fail := !ok.truth }
  | .zR_read, [i] => if i.u < 15 then ret (bits a 32 (b (.gpr i.u))) else { fail := true }
  | .zR_set, [i,x] => if i.u < 15 then store (.r i.u) x else { fail := true }
  | .zX_read, [i,w] => ret (X a b i.u w.u)
  | .zX_set, [i,w,x] => store (.x i.u w.u) x
  | .zSP_read, [] => ret (bits a 64 (b .sp))
  | .zPC_read, [] => ret (bits a 64 (b .pc))
  | .zSP_set, [x] => store .sp x
  | .zShift, [x,op,n,c] => ret (shift a x op.u n.u c.u)
  | .zShiftReg, [i,op,n,w] => ret (shift a (X a b i.u w.u) op.u n.u 0)
  | .zROR, [x,n] => ret (shift a x 3 n.u 0)
  | .zExtendReg, [i,ext,sh,w] => ret (extendReg a b i.u ext.u sh.u w.u)
  | .zAddWithCarry, [x,y,c] => ret (addCarry a x y c)
  | .zConditionHolds, [code] => ret (boolean (condition b code.u))
  | .zIsZero, [x] => ret (boolean (!x.truth))
  | .zIsZeroBit, [x] => ret (bits a 1 (if x.truth then 0 else 1))
  | .zCountLeadingZeroBits, [x] => ret (num (leadingZeros x.u x.w))
  | .zCountLeadingSignBits, [x] =>
    let v := if a.signed x.w x.v < 0 then a.inv x.w x.v else x.u
    ret (num (leadingZeros v x.w - 1))
  | .zBitCount, [x] =>
    let n := (List.range x.w).foldl (fun s i => s + a.slice i 1 x.v) 0
    ret (num n)
  | .zBitReverse, [x] =>
    let value := (List.range x.w).foldl (fun s i => (s <<< 1) + a.slice i 1 x.v) 0
    ret (bits a x.w value)
  | .zasl_Int, [x,u] => ret (num (if u.truth then x.v else a.signed x.w x.v))
  | .zRoundTowardsZero, [x] => ret x
  | .zSignedSat, [x,n] => ret (saturation a true false x n.u n.u)
  | .zUnsignedSat, [x,n] => ret (saturation a false false x n.u n.u)
  | .zSignedSatQ, [x,n] => ret (saturation a true true x n.u n.u)
  | .zZeroUnsignedSatQ, [x,n,w] => ret (saturation a false true x n.u w.u)
  | _, _ => { fail := true }

theorem samplingDisabled (a : Words) (b : CBank) (args : List Value) :
    (invoke a b .zSPESampleAddOpOther args).fail = true := by
  cases args <;> rfl

theorem noRead31 (a : Words) (b : CBank) (w : Nat) :
    X a b 31 w = bits a w 0 := by simp [X]

#print axioms samplingDisabled
#print axioms noRead31
end NiuePay.ConcreteScalar
