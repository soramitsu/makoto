import audit.WideDivision

/-!
Word equations for the two linked Apple ARM64 wide-division images.
wide_division_arm.py follows both edges of each branch. For every path it emits
a kernel equality between the actual register expressions and one of the
traces below. A trace records the taken conditions in order, followed by the
two result stores (wrapper) or X0 and X1 (quotient callee). The straight-line
lifter and the mapping from opcodes to the primitives here remain trusted.
-/
namespace Makoto.WideDivision.Arm
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Pair := Nat × Nat
abbrev Trace := List Bool × Pair
local notation "B" => (2^64 : Nat)
local notation "D" => (2^32 : Nat)

def lo (x : Nat) := x % B
def hi (x : Nat) := x / B
def splitW (x : Nat) : Pair := (lo x,hi x)
def join (l h : Nat) := l + h * B
def combine (p : Pair) := join p.1 p.2

-- Inputs to register operations are unsigned X words. W operations read and
-- write their low 32 bits. Multiplication, addition and subtraction commute
-- with truncation to the low bits. The zero-divisor result of UDIV is zero.
def zero (x : Nat) := decide (x = 0)
def nonzero (x : Nat) := decide (x ≠ 0)
def test64 (x : Nat) := nonzero (x &&& 64)
def eq32 (x y : Nat) := decide (x % D = y % D)
def bit (c : Bool) := if c then 1 else 0
def pick (c : Bool) (x y : Nat) := if c then x else y
def pick32 (c : Bool) (x y : Nat) := pick c x y % D
def bor (x y : Nat) := x ||| y
def band (x y : Nat) := x &&& y
def bxor (x y : Nat) := x ^^^ y
def and32 (x : Nat) := x &&& 32
def flip (x : Nat) := (x % D) ^^^ 1
def inv32 (x : Nat) := D - 1 - (x % D)
def mask (x : Nat) := if x / 2^63 = 0 then 0 else B - 1
def shl (x y : Nat) := lo (x * 2^(y % 64))
def shr (x y : Nat) := x / 2^(y % 64)
def twice (x : Nat) := shl x 1
def extr1 (x y : Nat) := lo (join y x / 2)
def extr32 (x y : Nat) := lo (join y x / D)
def insert32 (x y : Nat) := x % D + y % D * D
def orLeft (x y : Nat) := bor x (shl y 32)
def orRight (x y : Nat) := bor x (shr y 32)
def add (x y : Nat) := lo (x + y)
def add32 (x y : Nat) := (x + y) % D
def addMask (x y : Nat) := add x (mask y)
def carry (x y : Nat) := decide (B ≤ x+y)
def adc (x y : Nat) (c : Bool) := lo (x + y + bit c)
def sub (x y : Nat) := lo (B + x - y)
def sub32 (x y : Nat) := (D + x % D - y % D) % D
def subImm (x : Nat) := sub32 x 32
def ge (x y : Nat) := decide (x ≥ y)
def sbc (x y : Nat) (c : Bool) := lo (B + x - y - bit (!c))
def sge (x y : Nat) (c : Bool) := decide (x ≥ y + bit (!c))
def quot (x y : Nat) := x / y
def madd (x y z : Nat) := lo (x*y + z)
def mulhi (x y : Nat) := hi (x*y)
def msub (x y z : Nat) := sub z (lo (x*y))
def msub32 (x y z : Nat) := msub x y z % D

def diff (x y : Pair) : Pair :=
  (sub x.1 y.1, sbc x.2 y.2 (ge x.1 y.1))

def atLeast (x y : Pair) := sge x.2 y.2 (ge x.1 y.1)

def product (q d : Pair) : Pair :=
  (madd q.1 d.1 0, madd q.2 d.1 (madd q.1 d.2 (mulhi q.1 d.1)))

def scalarProduct (d : Pair) (e : Nat) : Pair :=
  (madd d.1 e 0, madd d.2 e (mulhi d.1 e))

def zeroPath (_n d : Nat) : Trace :=
  let v := bor (lo d) (hi d)
  ([zero v], (join 0 0, join 0 v))

def pairTests (n d : Nat) := [zero (bor (lo d) (hi d)), nonzero (bor (hi d) (hi n))]

def wordPath (n d : Nat) : Trace :=
  let q := quot (lo n) (lo d)
  (pairTests n d, (join q 0, join (msub q (lo d) (lo n)) (bor (hi d) (hi n))))

def callPath (n d : Nat) (q : Pair) : Trace :=
  (pairTests n d, (combine q, combine (diff (splitW n) (product q (splitW d)))))

def halfTest (n d : Pair) := atLeast (extr1 n.2 n.1, shr n.2 1) d
def wideTest (d : Pair) := nonzero (orRight d.2 d.1)
def largeTest (d : Pair) := nonzero (shr d.2 32)
def shortTest (n : Pair) := zero (shr n.2 32)

def unitPath (n d : Pair) : Trace :=
  ([halfTest n d], (bit (atLeast n d),0))

def smallPathArm (n d : Pair) : Trace :=
  let a := quot n.2 d.1
  let mid := extr32 (msub32 a d.1 n.2) n.1
  let b := quot mid d.1
  let low := insert32 n.1 (msub32 b d.1 mid)
  ([halfTest n d, wideTest d], (orLeft (quot low d.1) b, orRight a b))

def largePath (n d : Pair) : Trace :=
  let q := quot n.2 d.2
  let r := diff n (scalarProduct d q)
  ([halfTest n d, wideTest d, largeTest d], (sub q (bit (atLeast r d)),0))

-- LSLV/LSRV mask the shift to six bits. TST and CSEL cover shift 64.
def window (x : Pair) (s : Nat) :=
  pick (test64 s) (shr x.2 s) (bor (shl (twice x.2) (inv32 s)) (shr x.1 s))

def initial (n d : Pair) : Pair × Pair :=
  let s := pick (shortTest n) 32 64
  let k := and32 s
  let h := shr n.2 k
  let a := pick (test64 s) h (bor (shl (twice n.2) (inv32 s)) (shr n.1 k))
  let b := pick (test64 s) 0 h
  let f := nonzero d.2
  let q := quot a d.1
  ((pick f 0 q,0),(pick f a (msub q d.1 a),pick f b 0))

def normalizeArm (w s : Nat) : Pair :=
  let a := zero (shr w 48)
  let t := shl w (pick a 16 0)
  let b := zero (shr t 56)
  let u := shl t (pick b 8 0)
  let i := add32 (add32 (pick32 a (D - 16) 0) s) (pick32 b (D - 8) 0)
  let c := zero (shr u 60)
  let v := shl u (pick c 4 0)
  let e := zero (shr v 62)
  let z := shl v (pick e 2 0)
  let j := add32 (add32 i (pick32 c (D - 4) 0)) (pick32 e (D - 2) 0)
  let l := flip (shr z 63)
  (shr (shl z l) 32,sub32 j l)

def divisor (d : Pair) :=
  let s := pick32 (nonzero d.2) 64 32
  normalizeArm (window d (subImm s)) s

def push (p : Pair) (a : Nat) : Pair := (orLeft a p.1, extr32 p.2 p.1)

def repair (d : Pair) (p : Nat × Pair) : Nat × Pair :=
  let m := mask p.2.2
  let x := band m d.1
  let y := band m d.2
  (add p.1 m, (add x p.2.1, adc y p.2.2 (carry x p.2.1)))

def iterate (d v : Pair) (p : Pair × Pair) (r : Pair) : Pair × Pair :=
  let q := quot (window r v.2) v.1
  let z := repair d (repair d (q,diff r (scalarProduct d q)))
  (push p.1 z.1,z.2)

def middle (n d : Pair) (p : Pair × Pair) :=
  iterate d (divisor d) p (extr32 p.2.1 n.1,extr32 p.2.2 p.2.1)

def last (n d : Pair) (p : Pair × Pair) :=
  (iterate d (divisor d) p (insert32 n.1 p.2.1,extr32 p.2.2 p.2.1)).1

def mediumTests (n d : Pair) := [halfTest n d, wideTest d, largeTest d, shortTest n]

def shortPath (n d : Pair) : Trace :=
  (mediumTests n d, last n d (initial n d))

def longPath (n d : Pair) : Trace :=
  (mediumTests n d, last n d (middle n d (initial n d)))

def absArm (x : Pair) :=
  let m := mask x.2
  diff (bxor x.1 m,bxor x.2 m) (m,m)

def signArm (n d q : Pair) : Pair :=
  let neg := diff (0,0) q
  let same := eq32 (shr n.2 63) (shr d.2 63)
  (pick same q.1 neg.1,pick same q.2 neg.2)

def signedPath (path : Pair → Pair → Trace) (n d : Pair) : Trace :=
  let r := path (absArm n) (absArm d)
  (r.1,signArm n d r.2)

theorem combine_split (x : Nat) : combine (splitW x) = x := by
  simp only [combine,splitW,join,lo,hi]
  omega

theorem split_combine {x : Pair} (l : x.1 < B) :
    splitW (combine x) = x := by
  apply Prod.ext <;> simp only [combine,splitW,join,lo,hi] <;> omega

theorem diff_spec {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    diff (splitW n) (splitW d) = splitW ((2^128+n-d) % 2^128) := by
  simp only [diff,splitW,lo,hi,sub,sbc,bit,ge,Prod.mk.injEq]
  split <;> simp_all only [Bool.not_eq_true',decide_eq_false_iff_not] <;> omega

theorem atLeast_spec (n d : Nat) :
    atLeast (splitW n) (splitW d) = decide (n ≥ d) := by
  simp only [atLeast,splitW,lo,hi,sge,ge,bit,decide_eq_decide]
  split <;> simp_all only [Bool.not_eq_true',decide_eq_false_iff_not] <;> omega

theorem product_spec (q d : Nat) :
    product (splitW q) (splitW d) = splitW (q*d % 2^128) := by
  have expand : q*d = lo q*lo d + lo q*hi d*B + hi q*lo d*B + hi q*hi d*B*B := by
    calc
      _ = combine (splitW q) * combine (splitW d) := by rw [combine_split,combine_split]
      _ = _ := by
        simp only [combine,splitW,join,Nat.add_mul,Nat.mul_add]
        ac_rfl
  rw [expand]
  simp only [product,splitW,madd,mulhi,lo,hi,Prod.mk.injEq]
  omega

theorem scalar_spec {q : Nat} (d : Nat) (word : q < B) :
    scalarProduct (splitW d) q = splitW (q*d % 2^128) := by
  rw [← product_spec]
  simp only [scalarProduct,splitW,product,hi,lo,Nat.mod_eq_of_lt word,
    Nat.div_eq_of_lt word,madd,mulhi,Nat.zero_mul,Nat.zero_add,Nat.mod_mod,
    Nat.mul_comm q]

theorem msub_spec {n : Nat} (d : Nat) (hn : n < B) :
    msub (quot n d) d n = n%d := by
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm] at h
  simp only [msub,quot,sub,lo]
  omega

theorem bor_zero (x y : Nat) : bor x y = 0 ↔ x = 0 ∧ y = 0 := by
  have hx : x ≤ (x ||| y) := Nat.left_le_or
  have hy : y ≤ (x ||| y) := Nat.right_le_or
  constructor
  · unfold bor
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem pair_word (n d : Nat) :
    bor (hi d) (hi n) = 0 ↔ (n ||| d) / B = 0 := by
  have left : n ≤ (n ||| d) := Nat.left_le_or
  have right : d ≤ (n ||| d) := Nat.right_le_or
  rw [bor_zero,hi,hi]
  constructor
  · intro h
    have lt := Nat.or_lt_two_pow (show n < B by omega) (show d < B by omega)
    omega
  · omega

def runPair (n d : Nat) (q : Pair) : Pair :=
  if zero (bor (lo d) (hi d)) then (zeroPath n d).2
  else if nonzero (bor (hi d) (hi n)) then (callPath n d q).2
  else (wordPath n d).2

theorem pair_spec {n d q : Nat} (hn : n < 2^128) :
    runPair n d (splitW q) =
    if d = 0 then (0,0)
    else if (n ||| d) / B = 0 then (lo n / lo d,lo n % lo d)
    else (q,residual n d q) := by
  have test : zero (bor (lo d) (hi d)) = true ↔ d = 0 := by
    simp only [zero,decide_eq_true_eq,bor_zero,lo,hi]
    omega
  unfold runPair
  by_cases h : d = 0
  · rw [if_pos (test.mpr h),if_pos h,h]
    rfl
  rw [if_neg (mt test.mp h),if_neg h]
  by_cases fast : bor (hi d) (hi n) = 0
  · rw [if_pos ((pair_word n d).mp fast),if_neg (by simp [nonzero,fast])]
    simp only [wordPath,fast,join,msub_spec _ (show lo n < B by unfold lo; omega),
      Nat.zero_mul,Nat.add_zero]
    rfl
  · rw [if_neg (mt (pair_word n d).mpr fast),if_pos (by simp [nonzero,fast])]
    simp only [callPath,product_spec,diff_spec hn (Nat.mod_lt _ (by decide : 0 < 2^128)),
      combine_split,residual]

theorem half_spec (n d : Nat) :
    halfTest (splitW n) (splitW d) = decide (n/2 ≥ d) := by
  unfold halfTest
  have h : (extr1 (hi n) (lo n),shr (hi n) 1) = splitW (n/2) := by
    simp only [splitW,extr1,shr,show 1 % 64 = 1 by decide,join,hi,lo,Prod.mk.injEq]
    omega
  rw [show (extr1 (splitW n).2 (splitW n).1,shr (splitW n).2 1) = splitW (n/2) from h,
    atLeast_spec]

theorem wide_spec (d : Nat) : wideTest (splitW d) = decide (D ≤ d) := by
  simp only [wideTest,nonzero,orRight,splitW,shr,show 32 % 64 = 32 by decide,hi,lo,decide_eq_decide,Ne,bor_zero]
  omega

theorem large_spec (d : Nat) : largeTest (splitW d) = decide (d / 2^96 ≠ 0) := by
  simp only [largeTest,nonzero,splitW,shr,show 32 % 64 = 32 by decide,hi,decide_eq_decide]
  omega

theorem short_spec (n : Nat) : shortTest (splitW n) = decide (n / 2^96 = 0) := by
  simp only [shortTest,zero,splitW,shr,show 32 % 64 = 32 by decide,hi,decide_eq_decide]
  omega

theorem large_result {n d : Nat} (hn : n < 2^128)  :
    (largePath (splitW n) (splitW d)).2 =
      let e := hi n / hi d
      splitW (if residual n d e ≥ d then decrement e else e) := by
  let e := hi n / hi d
  have ew : e < B := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold hi; omega)
  change (sub e (bit (atLeast (diff (splitW n) (scalarProduct (splitW d) e))
    (splitW d))),0) = _
  rw [scalar_spec _ ew, diff_spec hn (Nat.mod_lt _ (by decide : 0 < 2^128)),atLeast_spec]
  change (sub e (bit (decide (residual n d e ≥ d))),0) = splitW (if residual n d e ≥ d then decrement e else e)
  have nn := Nat.zero_le e
  split <;> rename_i h <;> simp only [h,decide_true,decide_false,bit,if_true,
    Bool.false_eq_true,if_false,splitW,lo,hi,sub,decrement,Prod.mk.injEq] <;> omega

theorem xor_mask {x : Nat} (h : x < B) : bxor x (B-1) = B-1-x := by
  have eq := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat 64 x))
  rw [BitVec.toNat_xor,BitVec.toNat_not,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h] at eq
  exact eq

theorem abs_spec (x : BitVec 128) :
    absArm (splitW x.toNat) = splitW (magnitude x).toNat := by
  have hx := x.isLt
  have hh : hi x.toNat < B := by unfold hi; omega
  have hl : lo x.toNat < B := by unfold lo; omega
  rw [absArm,magnitude]
  by_cases neg : negative x = true
  · rw [if_pos neg,BitVec.toNat_neg]
    rw [negative,decide_eq_true_eq] at neg
    have m : mask (hi x.toNat) = B - 1 := by
      simp only [mask,hi]
      rw [if_neg (by omega)]
    simp only [splitW,m,xor_mask hh,xor_mask hl]
    simp only [diff,sub,sbc,ge,bit,lo,hi,Prod.mk.injEq]
    split <;> simp_all only [Bool.not_eq_true',decide_eq_false_iff_not] <;> omega
  · rw [if_neg neg]
    rw [negative,decide_eq_true_eq] at neg
    have m : mask (hi x.toNat) = 0 := by
      simp only [mask,hi]
      rw [if_pos (by omega)]
    change diff (bxor (lo x.toNat) (mask (hi x.toNat)),bxor (hi x.toNat) (mask (hi x.toNat)))
      _ = _
    simp only [splitW,m,bxor,Nat.xor_zero]
    exact (diff_spec hx (show 0 < 2^128 by decide)).trans (congrArg splitW (by omega))

theorem sign_spec (a b : BitVec 128) {q : Nat} (hq : q < 2^128) :
    signArm (splitW a.toNat) (splitW b.toNat) (splitW q) =
      splitW (if negative a != negative b then (2^128-q)%2^128 else q) := by
  have sa := a.isLt
  have sb := b.isLt
  have same : eq32 (shr (hi a.toNat) 63) (shr (hi b.toNat) 63) = true ↔
      ¬ (negative a != negative b) = true := by
    simp only [negative,eq32,shr,show 63 % 64 = 63 by decide,hi,decide_eq_true_eq,
      bne_iff_ne,Classical.not_not,decide_eq_decide]
    omega
  have neg : diff (0,0) (splitW q) = splitW ((2^128-q) % 2^128) :=
    diff_spec (show 0 < 2^128 by decide) hq
  unfold signArm
  split
  next h =>
    have ne := mt same.mp (fun hn => hn h)
    simp only [neg,show (splitW a.toNat).2 = hi a.toNat from rfl,
      show (splitW b.toNat).2 = hi b.toNat from rfl,pick,if_neg ne]
  next h =>
    simp only [show (splitW a.toNat).2 = hi a.toNat from rfl,
      show (splitW b.toNat).2 = hi b.toNat from rfl,pick,if_pos (same.mpr h)]

theorem orLeft_spec {a : Nat} (x : Nat) (ha : a < D) :
    orLeft a x = x % D * D + a := by
  have h : shl x 32 = (x % D) <<< 32 := by
    rw [shl,lo,Nat.shiftLeft_eq,show 32 % 64 = 32 by decide]
    omega
  rw [orLeft,bor,Nat.or_comm,h,← Nat.shiftLeft_add_eq_or_of_lt ha,Nat.shiftLeft_eq]

theorem push_spec {a : Nat} (x : Nat) (ha : a < D) :
    push (splitW x) a = splitW ((x * D + a) % 2^128) := by
  simp only [push,splitW,orLeft_spec _ ha,extr32,join,hi,lo,Prod.mk.injEq]
  omega

theorem small_result {n d : Nat} (hn : n < 2^128) (hd : 0 < d) (ds : d < D) :
    (smallPathArm (splitW n) (splitW d)).2 = splitW (n / d) := by
  let mid := (hi n % d) * D + (n / D % D)
  let low := (n / D % d) * D + n % D
  have hw : hi n < B := by unfold hi; omega
  have mw : mid < B := by
    have h := Nat.mod_lt (hi n) hd
    unfold mid
    omega
  obtain ⟨fit1,q1,r1⟩ := appendDigit (n := n / B) hd (Nat.mod_lt (n / D) (by decide : 0 < D))
  obtain ⟨fit2,q2,_⟩ := appendDigit (n := n / D) hd (Nat.mod_lt n (by decide : 0 < D))
  rw [highJoin] at q1 r1
  rw [digitsJoin] at q2
  change mid < D*d at fit1
  change low < D*d at fit2
  change n / D / d = hi n / d * D + mid / d at q1
  change n / d = n / D / d * D + low / d at q2
  have m : mid / d < D := (Nat.div_lt_iff_lt_mul hd).mpr fit1
  have l : low / d < D := (Nat.div_lt_iff_lt_mul hd).mpr fit2
  have a : extr32 (msub32 (quot (hi n) d) d (hi n)) (lo n) = mid := by
    rw [msub32,msub_spec d hw]
    have h := Nat.mod_lt (hi n) hd
    unfold mid extr32 join lo
    omega
  have b : insert32 (lo n) (msub32 (quot mid d) d mid) = low := by
    rw [msub32,msub_spec d mw,insert32]
    change n / D % d = mid % d at r1
    rw [← r1]
    have h := Nat.mod_lt (n / D) hd
    unfold low lo
    omega
  have c : orRight (quot (hi n) d) (quot mid d) = hi n / d := by
    rw [orRight,shr,show 32 % 64 = 32 by decide,quot,quot,Nat.div_eq_of_lt m,bor,Nat.or_zero]
  simp only [smallPathArm,splitW,show lo d = d from Nat.mod_eq_of_lt (by omega),a,b,c]
  rw [quot,orLeft_spec _ l,quot,q2,q1]
  simp only [Prod.mk.injEq,lo,hi]
  have nn := Nat.zero_le (hi n / d)
  have nm := Nat.zero_le (mid / d)
  have nl := Nat.zero_le (low / d)
  omega

-- The variable-shift window

theorem shl_spec {s : Nat} (h : Nat) (hs : s < 64) :
    shl (twice h) (inv32 s) = (h % 2^s) <<< (64-s) := by
  have k : inv32 s % 64 = 63 - s := by unfold inv32; omega
  have t : 2^s * 2^(64-s) = B := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [shl,k,twice,shl,lo,lo,show 1 % 64 = 1 by decide,
    Nat.mod_mul_mod, Nat.mul_assoc,← Nat.pow_add,show 1 + (63-s) = 64-s by omega,
    ← t,Nat.mul_mod_mul_right,Nat.shiftLeft_eq]

theorem window_spec {s : Nat} {x : Nat} (hx : x < 2^128) (hs : s ≤ 64) :
    window (splitW x) s = lo (x / 2^s) := by
  by_cases full : s = 64
  · subst s
    change hi x / 1 = lo (x / B)
    unfold hi lo
    omega
  have lt : s < 64 := by omega
  have off : test64 s = false := by
    have h : ∀ i : Fin 64, test64 i = false := by decide +kernel
    exact h ⟨s,lt⟩
  have t : 2^(64-s) * 2^s = B := by rw [← Nat.pow_add,Nat.sub_add_cancel hs]
  have u : 2^s * 2^(64-s) = B := by rw [Nat.mul_comm,t]
  have pos : 0 < 2^s := Nat.pow_pos (by decide)
  have l : lo x / 2^s < 2^(64-s) := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [t]; unfold lo; omega)
  have small : lo x / 2^s < B :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by unfold lo; omega)
  have eq : x / 2^s = lo x / 2^s + hi x * 2^(64-s) := by
    calc
      _ = (lo x + hi x * B) / 2^s := congrArg (· / 2^s) (combine_split x).symm
      _ = _ := by rw [← t,← Nat.mul_assoc,Nat.add_mul_div_right _ _ pos]
  have mod : (hi x * 2^(64-s)) % B = hi x % 2^s * 2^(64-s) := by
    rw [← u,Nat.mul_mod_mul_right]
  have fit : lo x / 2^s + hi x % 2^s * 2^(64-s) < B := by
    have bound := Nat.mul_le_mul_right (2^(64-s)) (Nat.succ_le_of_lt (Nat.mod_lt (hi x) pos))
    rw [Nat.succ_mul,u] at bound
    omega
  simp only [window,splitW,pick,off,Bool.false_eq_true,if_false,shl_spec _ lt,
    shr,Nat.mod_eq_of_lt lt,bor]
  rw [← Nat.shiftLeft_add_eq_or_of_lt l,Nat.shiftLeft_eq,eq, show lo (lo x / 2^s + hi x * 2^(64-s)) = _ from
    Nat.add_mod (lo x / 2^s) (hi x * 2^(64-s)) B,
    Nat.mod_eq_of_lt small,mod,Nat.mod_eq_of_lt fit,Nat.add_comm]

-- Normalization and the two conditional corrections

private def normStep (first : Bool) (k : Nat) (p : Pair) : Pair :=
  let c := zero (shr p.1 (64-k))
  let offset := pick32 c (D-k) 0
  (shl p.1 (pick c k 0),if first then add32 offset p.2 else add32 p.2 offset)

private def normLast (p : Pair) : Pair :=
  let k := flip (shr p.1 63)
  (shr (shl p.1 k) 32,sub32 p.2 k)

private def ready (left : Nat) (p : Pair) := p.1 < B ∧ left < p.2 ∧ p.2 ≤ 64

private theorem norm_step {k left : Nat} {p : Pair} (first : Bool)
    (h : ready (k + left) p) (pos : 0 < k) :
    normStep first k p = shiftStep k p ∧ ready left (shiftStep k p) := by
  obtain ⟨word,minS,maxS⟩ := h
  have lt : k < 64 := by omega
  have c : zero (shr p.1 (64-k)) = true ↔ p.1 < 2^(64-k) := by
    rw [zero,shr,Nat.mod_eq_of_lt (show 64-k < 64 by omega),decide_eq_true_eq,Nat.div_eq_zero_iff]
    exact or_iff_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have fit : p.1 * 2^k % B < B := Nat.mod_lt _ (by decide)
  by_cases a : p.1 < 2^(64-k)
  · have eq := c.mpr a
    simp only [normStep,shiftStep,eq,pick,pick32,if_true,if_pos a,ready,fit,
      shl,lo,Nat.mod_eq_of_lt lt,Nat.shiftLeft_eq,add32]
    cases first <;> simp only [if_true,Bool.false_eq_true,if_false,Prod.mk.injEq,true_and] <;> omega
  · have eq : zero (shr p.1 (64-k)) = false := Bool.eq_false_iff.mpr (mt c.mp a)
    simp only [normStep,shiftStep,eq,pick,pick32,Bool.false_eq_true,if_false,if_neg a,
      ready,shl,Nat.zero_mod,Nat.pow_zero,Nat.mul_one,add32]
    cases first <;> apply And.intro
    all_goals first | (apply Prod.ext <;> simp [Arm.lo] <;> omega) | omega

private theorem norm_last {p : Pair} (h : ready 1 p) :
    normLast p = ((shiftStep 1 p).1 / D,(shiftStep 1 p).2) := by
  obtain ⟨word,minS,maxS⟩ := h
  by_cases a : p.1 < 2^63
  · have c : flip (shr p.1 63) = 1 := by
      rw [shr,show 63 % 64 = 63 by decide,Nat.div_eq_of_lt a]
      rfl
    rw [normLast,shiftStep,if_pos a]
    simp only [c]
    simp only [sub32,shr,show 32 % 64 = 32 by decide,Prod.mk.injEq,shl,lo,Nat.shiftLeft_eq,
      show 1 % 64 = 1 by decide,true_and]
    omega
  · have c : flip (shr p.1 63) = 0 := by
      rw [shr,show 63 % 64 = 63 by decide,show p.1 / 2^63 = 1 by omega]
      rfl
    rw [normLast,shiftStep,if_neg a]
    simp only [c]
    simp only [shl,shr,lo,Nat.zero_mod,Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt word,
      show 32 % 64 = 32 by decide,sub32,Prod.mk.injEq,true_and]
    omega

theorem normalize_spec {w s : Nat} (hw : w < B) (hs : 32 ≤ s) (bound : s ≤ 64) :
    normalizeArm w s = ((shifts w s).1 / D,(shifts w s).2) := by
  have start : ready (16+15) (w,s) := ⟨hw,hs,bound⟩
  have ⟨a,h₁⟩ := norm_step (k := 16) (left := 15) true start (by decide)
  have ⟨b,h₂⟩ := norm_step (k := 8) (left := 7) false h₁ (by decide)
  have ⟨c,h₃⟩ := norm_step (k := 4) (left := 3) false h₂ (by decide)
  have ⟨d,h₄⟩ := norm_step (k := 2) (left := 1) false h₃ (by decide)
  change normLast (normStep false 2 (normStep false 4 (normStep false 8
    (normStep true 16 (w,s))))) = _
  rw [a,b,c,d,norm_last h₄]
  rfl

def normalized (d : Nat) (v : Pair) :=
  v.2 ≤ 64 ∧ 2^31 ≤ v.1 ∧ v.1 < D ∧ v.1 = d / 2^v.2

theorem divisor_spec {d : Nat} (lower : D ≤ d) (upper : d < 2^96) :
    normalized d (divisor (splitW d)) := by
  have h : d < 2^128 := by omega
  by_cases w : hi d = 0
  · have fit : d < B := by unfold hi at w; omega
    have eq : pick32 (nonzero (splitW d).2) 64 32 = 32 := by
      simp only [splitW,w]
      rfl
    rw [divisor]
    simp only [eq,show subImm 32 = 0 from rfl,window_spec h (show 0 ≤ 64 by decide)]
    rw [normalize_spec (by unfold lo; omega) (by decide) (by decide)]
    exact (shiftWindow (d := d) (base := 0) (by decide) (by simpa using lower) (by simpa using fit)).2
  · have low : B ≤ d := by unfold hi at w; omega
    have eq : pick32 (nonzero (splitW d).2) 64 32 = 64 := by
      have ne : nonzero (hi d) = true := decide_eq_true w
      simp only [splitW,ne]
      rfl
    rw [divisor]
    simp only [eq,show subImm 64 = 32 from rfl,window_spec h (show 32 ≤ 64 by decide)]
    rw [normalize_spec (by unfold lo; omega) (by decide) (by decide)]
    exact (shiftWindow (d := d) (base := 32) (by decide) (by omega) (by omega)).2

def encodeTrial (z : Pair) := (z.1,splitW z.2)

theorem repair_spec {d : Nat} {z : Pair} (hd : d < 2^128) (hq : z.1 < B)
    (hr : z.2 < 2^128) :
    repair (splitW d) (encodeTrial z) = encodeTrial (correct d z) := by
  have dl : lo d < B := by unfold lo; omega
  have dh : hi d < B := by unfold hi; omega
  by_cases neg : 2^127 ≤ z.2
  · have m : mask (hi z.2) = B-1 := by rw [mask,if_neg (by unfold hi; omega)]
    have a : band (B-1) (lo d) = lo d := by
      rw [band,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt dl]
    have b : band (B-1) (hi d) = hi d := by
      rw [band,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt dh]
    simp only [repair,encodeTrial,splitW,m,a,b,correct,if_pos neg]
    simp only [decrement,add,adc,carry,hi,lo,bit,Prod.mk.injEq,decide_eq_true_eq]
    split <;> omega
  · have m : mask (hi z.2) = 0 := by rw [mask,if_pos (by unfold hi; omega)]
    simp only [repair,encodeTrial,splitW,m,correct,if_neg neg,band,Nat.zero_and]
    simp only [add,adc,carry,hi,lo,bit,Prod.mk.injEq,decide_eq_true_eq]
    split <;> omega

-- First quotient digit

def qr (n d : Nat) := (splitW (n/d),splitW (n%d))

private def startPair (n d : Pair) :=
  let f := nonzero d.2
  let q := quot n.1 d.1
  ((pick f 0 q,0),(pick f n.1 (msub q d.1 n.1),pick f n.2 0))

private theorem start_spec {n : Nat} (d : Nat) (h : n < B) :
    startPair (n,0) (splitW d) = qr n d := by
  have quotient := Nat.div_le_self n d
  have rem := Nat.mod_le n d
  have split : ∀ x, x ≤ n → splitW x = (x,0) := by
    intro x hx
    simp only [splitW,lo,hi,Prod.mk.injEq]
    omega
  rw [qr,split _ quotient,split _ rem]
  by_cases w : hi d = 0
  · have hd : d < B := by unfold hi at w; omega
    simp only [startPair,splitW,w,show lo d = d from Nat.mod_eq_of_lt hd,msub_spec d h]
    rfl
  · have lt : n < d := by unfold hi at w; omega
    have ne : nonzero (hi d) = true := decide_eq_true w
    simp only [startPair,splitW,ne,pick,if_true,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem initial_spec {n : Nat} (d : Nat) (hn : n < 2^128) :
    initial (splitW n) (splitW d) =
      if n / 2^96 = 0 then qr (n/D) d else qr (n/B) d := by
  let s := pick (shortTest (splitW n)) 32 64
  let a := pick (test64 s) (shr (hi n) (and32 s))
    (bor (shl (twice (hi n)) (inv32 s)) (shr (lo n) (and32 s)))
  let b := pick (test64 s) 0 (shr (hi n) (and32 s))
  change startPair (a,b) (splitW d) = _
  by_cases short : n / 2^96 = 0
  · have ss : s = 32 := by simp [s,pick,short_spec,short]
    have low : a = n/D := by
      unfold a
      rw [ss]
      change window (splitW n) 32 = n/D
      rw [window_spec hn (by decide),lo,Nat.mod_eq_of_lt (by omega)]
    have high : b = 0 := by
      unfold b
      rw [ss]
      change n / B / D = 0
      omega
    rw [low,high,start_spec d (by omega),if_pos short]
  · have ss : s = 64 := by simp [s,pick,short_spec,short]
    have low : a = n/B := by unfold a; rw [ss]; change n / B / 1 = n / B; omega
    have high : b = 0 := by unfold b; rw [ss]; rfl
    rw [low,high,start_spec d (by omega),if_neg short]

-- Combining the corrected digits

private theorem trials {r d : Nat} {v : Pair} (hd : 0 < d) (small : d < 2^96)
    (fit : r < D*d) (ok : normalized d v) :
    let q := quot (window (splitW r) v.2) v.1
    repair (splitW d) (repair (splitW d)
      (q,diff (splitW r) (scalarProduct (splitW d) q))) =
        (r/d,splitW (r%d)) := by
  have cap : r < 2^128 := Nat.lt_trans fit
    (Nat.mul_lt_mul_of_pos_left small (by decide : 0 < D))
  have hd' : d < 2^128 := by omega
  obtain ⟨bound,low,high,eq⟩ := ok
  rw [eq] at low high
  obtain ⟨word,guess,_,corrected⟩ := digit hd (Nat.pow_pos (by decide)) small fit low high
  simp only [window_spec cap bound,eq,lo,Nat.mod_eq_of_lt word,quot,scalar_spec d guess,
    diff_spec cap (Nat.mod_lt _ (by decide : 0 < 2^128))]
  let e := r / 2^v.2 / (d / 2^v.2)
  let z := (e,residual r d e)
  have qfit : z.1 < B := guess
  have rfit : z.2 < 2^128 := Nat.mod_lt _ (by decide)
  have next : (correct d z).1 < B ∧ (correct d z).2 < 2^128 := by
    unfold correct
    split
    · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
    · exact ⟨qfit,rfit⟩
  change repair _ (repair _ (encodeTrial z)) = _
  rw [repair_spec hd' qfit rfit,repair_spec hd' next.1 next.2]
  exact congrArg encodeTrial corrected

private theorem iterate_spec {n d a : Nat} (hd : D ≤ d) (small : d < 2^96)
    (fit : n*D+a < 2^128) (low : a < D) :
    iterate (splitW d) (divisor (splitW d)) (qr n d) (splitW (n%d * D + a)) =
      qr (n*D+a) d := by
  have pos : 0 < d := by omega
  obtain ⟨fits,q,r⟩ := appendDigit (n := n) pos low
  have dig : (n%d * D + a) / d < D := (Nat.div_lt_iff_lt_mul pos).mpr fits
  have bound : (n/d)*D + (n%d * D + a)/d < 2^128 := by
    rw [← q]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fit
  have exactDigit := trials pos small fits (divisor_spec hd small)
  unfold iterate
  simp only [exactDigit,qr,q,r,push_spec _ dig,Nat.mod_eq_of_lt bound]

private theorem last_spec {n d : Nat} (hn : n < 2^128) (hd : D ≤ d) (small : d < 2^96) :
    last (splitW n) (splitW d) (qr (n/D) d) = splitW (n/d) := by
  have eq : (insert32 (splitW n).1 (qr (n/D) d).2.1,
      extr32 (qr (n/D) d).2.2 (qr (n/D) d).2.1) =
      splitW (n/D%d * D + n%D) := by
    have h := Nat.mod_lt (n/D) (show 0 < d by omega)
    simp only [qr,splitW,insert32,extr32,join,hi,lo,Prod.mk.injEq]
    omega
  rw [last,eq,iterate_spec hd small (by rw [digitsJoin]; exact hn)
    (Nat.mod_lt _ (by decide)),digitsJoin]
  rfl

theorem medium_result {n d : Nat} (hn : n < 2^128) (hd : D ≤ d) (small : d < 2^96) :
    (if shortTest (splitW n) then (shortPath (splitW n) (splitW d)).2
     else (longPath (splitW n) (splitW d)).2) = splitW (n/d) := by
  simp only [shortTest,shortPath,longPath,initial_spec d hn]
  by_cases h : n / 2^96 = 0
  · simp only [if_pos h]
    rw [show zero (shr (splitW n).2 32) = true from
      (short_spec n).trans (decide_eq_true h),if_pos rfl,last_spec hn hd small]
  have test : shortTest (splitW n) = false := (short_spec n).trans (decide_eq_false h)
  have fit : n / B * D + n / D % D < 2^128 := by rw [highJoin]; omega
  have eq : (extr32 (qr (n/B) d).2.1 (splitW n).1,
      extr32 (qr (n/B) d).2.2 (qr (n/B) d).2.1) =
      splitW (n/B%d * D + n/D%D) := by
    have rem := Nat.mod_lt (n/B) (show 0 < d by omega)
    simp only [qr,splitW,extr32,join,hi,lo,Prod.mk.injEq]
    omega
  unfold shortTest at test
  simp only [if_neg h,test,Bool.false_eq_true,if_false]
  rw [middle,eq,iterate_spec hd small fit (Nat.mod_lt _ (by decide)),highJoin,last_spec hn hd small]

-- Link the branch tests and words to the mathematical operations.

def quotient (n d : Pair) : Pair :=
  if halfTest n d then
    if wideTest d then
      if largeTest d then (largePath n d).2
      else if shortTest n then (shortPath n d).2 else (longPath n d).2
    else (smallPathArm n d).2
  else (unitPath n d).2

theorem quotient_correct {n d : Nat} (fit : n < 2^128) (nz : 0 < d) :
    quotient (splitW n) (splitW d) = splitW (n / d) := by
  rw [quotient, half_spec, wide_spec, large_spec]
  by_cases twice : n / 2 ≥ d
  · rw [if_pos (decide_eq_true twice)]
    by_cases wide : 2^32 ≤ d
    · rw [if_pos (decide_eq_true wide)]
      by_cases big : d / 2^96 ≠ 0
      · rw [if_pos (decide_eq_true big), large_result fit]
        exact congrArg splitW (large fit (by omega : 2^96 ≤ d) (by omega))
      · rw [if_neg (mt decide_eq_true_eq.mp big)]
        exact medium_result fit wide (by omega)
    · rw [if_neg (mt decide_eq_true_eq.mp wide)]
      exact small_result fit nz (by omega)
  · rw [if_neg (mt decide_eq_true_eq.mp twice), ← udiv_correct fit nz]
    simp only [udiv, if_pos (by omega : d > n / 2), unitPath, atLeast_spec, bit,
      decide_eq_true_eq]
    split <;> rfl

theorem unsigned_pair {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    runPair n d (quotient (splitW n) (splitW d)) =
      if d = 0 then (0,0) else (n/d,n%d) := by
  by_cases zeroD : d = 0
  · rw [zeroD, runPair, if_pos (by rfl), if_pos rfl]
    rfl
  have nz : 0 < d := by omega
  rw [quotient_correct hn nz, pair_spec hn, ← unsigned_correct hn hd]
  simp only [unsigned, udiv_correct hn nz, lo]

def signedLeaf (n d : Pair) :=
  signArm n d (quotient (absArm n) (absArm d))

theorem signed_leaf (a b : BitVec 128) (nz : b ≠ 0) :
    signedLeaf (splitW a.toNat) (splitW b.toNat) = splitW (signedQuotient a b).toNat := by
  have pos : 0 < (magnitude b).toNat := by
    have nr : b.toInt ≠ 0 := BitVec.toInt_ne.mpr nz
    rw [magnitude_correct]
    omega
  have cap := Nat.lt_of_le_of_lt
    (Nat.div_le_self (magnitude a).toNat (magnitude b).toNat) (magnitude a).isLt
  rw [signedLeaf,abs_spec,abs_spec,quotient_correct (magnitude a).isLt pos,sign_spec a b cap]
  simp only [signedQuotient, udiv_correct (magnitude a).isLt pos]
  split <;> simp only [BitVec.toNat_neg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]

def asWords (p : Pair) : BitVec 128 × BitVec 128 :=
  (BitVec.ofNat 128 p.1,BitVec.ofNat 128 p.2)

def rawSigned (a b : BitVec 128) :=
  asWords (runPair a.toNat b.toNat (signedLeaf (splitW a.toNat) (splitW b.toNat)))

theorem signed_pair (a b : BitVec 128) : rawSigned a b = signed a b := by
  by_cases nz : b = 0
  · subst b
    rw [rawSigned, runPair, if_pos (by rfl), signed, if_pos rfl]
    rfl
  have nonzero : b.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  rw [rawSigned, signed_leaf a b nz, pair_spec a.isLt, if_neg nonzero, signed, if_neg nz]
  split
  · rfl
  · simp only [asWords, residual, Prod.mk.injEq]
    constructor
    · simp
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_mod, BitVec.toNat_sub,BitVec.toNat_mul,Nat.mul_comm b.toNat]
    congr 1
    omega

theorem signed_result (a b : BitVec 128) :
    rawSigned a b = if b = 0 then (0,0) else (a.sdiv b,a.srem b) := by
  rw [signed_pair,signed_correct]

theorem checked_result (a b : BitVec 128) :
    (if signedFault a b then none
     else some ((rawSigned a b).1.toInt,(rawSigned a b).2.toInt)) =
      if b.toInt = 0 ∨ (a.toInt = -(2^127) ∧ b.toInt = -1) then none
      else some (a.toInt.tdiv b.toInt,a.toInt.tmod b.toInt) := by
  rw [signed_pair]
  exact checkedSigned_correct a b

#print axioms quotient_correct
#print axioms unsigned_pair
#print axioms signed_leaf
#print axioms signed_pair
#print axioms signed_result
#print axioms checked_result
end Makoto.WideDivision.Arm
namespace Makoto.WideDivision.Arm
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Keep the result of each trace whose tested flags match every branch
direction on that trace. A singleton proves both coverage and uniqueness. -/
def select : List (List Bool × Trace) → List Pair
  | [] => []
  | (taken, tests, result) :: rest =>
    if taken == tests then result :: select rest else select rest

def pairs (n d : Nat) (q : Pair) : List (List Bool × Trace) :=
  [([true], zeroPath n d), ([false,false], wordPath n d), ([false,true], callPath n d q)]

def leaves (n d : Pair) : List (List Bool × Trace) :=
  [([false], unitPath n d), ([true,false], smallPathArm n d),
   ([true,true,true], largePath n d), ([true,true,false,true], shortPath n d),
   ([true,true,false,false], longPath n d)]

theorem pair_unique (n d : Nat) (q : Pair) :
    select (pairs n d q) = [runPair n d q] := by
  simp only [pairs, select, runPair, zeroPath, wordPath, callPath, pairTests]
  cases zero (bor (lo d) (hi d)) <;> cases nonzero (bor (hi d) (hi n)) <;> rfl

theorem leaf_unique (n d : Pair) : select (leaves n d) = [quotient n d] := by
  simp only [leaves, select, quotient, unitPath, smallPathArm, largePath, shortPath, longPath,
    mediumTests]
  cases halfTest n d <;> cases wideTest d <;> cases largeTest d <;> cases shortTest n <;> rfl

theorem linked_unsigned {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    (select (leaves (splitW n) (splitW d))).flatMap (fun q => select (pairs n d q)) =
      [if d = 0 then (0,0) else (n/d,n%d)] := by
  simp only [leaf_unique,List.flatMap_singleton,pair_unique,unsigned_pair hn hd]

theorem linked_signed (a b : BitVec 128) :
    let n := splitW a.toNat
    let d := splitW b.toNat
    ((select (leaves (absArm n) (absArm d))).flatMap (fun q =>
      select (pairs a.toNat b.toNat (signArm n d q)))).map asWords =
      [if b = 0 then (0,0) else (a.sdiv b,a.srem b)] := by
  dsimp only
  rw [leaf_unique,List.flatMap_singleton,pair_unique,List.map_singleton,← signed_result]
  rfl

#print axioms pair_unique
#print axioms leaf_unique
#print axioms linked_unsigned
#print axioms linked_signed
end Makoto.WideDivision.Arm
