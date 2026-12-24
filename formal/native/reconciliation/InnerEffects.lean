import ExecutionOperands

/-! SVE predicate count operations, after the common enable check.
The state holds packed register values. The upper-bit policy retained
by the generated P and Z writes is a permitted source choice. -/
namespace NiuePay.InnerEffects
open ExecutionOperands
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive Op where
  | count | add | sub | qadd | qsub | zadd | zsub | zqadd | zqsub | pred
  deriving DecidableEq

structure Arguments where
  length : Nat
  size : Nat
  scalarWidth : Nat
  pattern : BitVec 5
  factor : Nat
  dest : Nat
  unsigned : Bool
  setFlags : Bool

structure State where
  x : Nat → Nat
  z : Nat → Nat
  p : Nat → Nat
  nzcv : Bool × Bool × Bool × Bool

def lengths := [128,256,512,1024,2048]
def sizes := [8,16,32,64]
def wellFormed (a : Arguments) (op : Op) :=
  a.length ∈ lengths ∧ a.size ∈ sizes ∧
  a.scalarWidth ∈ [32,64] ∧ 1 ≤ a.factor ∧ a.factor ≤ 16 ∧
  a.dest < (if op = .pred then 16 else 32)

def count (n p : Nat) :=
  if p = 0 ∨ p = 31 then n
  else if p = 29 then n - n % 4
  else if p = 30 then n - n % 3
  else if p ≤ 13 then
    let k := if p ≤ 8 then p else 2^(p-5)
    if n ≥ k then k else 0
  else 0

theorem count_limit (n p : Nat) : count n p ≤ n := by
  simp only [count]
  repeat' first | split | omega

theorem lanes (a : Arguments) (op : Op) (valid : wellFormed a op) :
    0 < a.length / a.size ∧ a.length / a.size * a.size = a.length ∧
    a.length / a.size * (a.size / 8) = a.length / 8 ∧
    a.length / a.size ≤ 256 := by
  have h : ∀ l ∈ lengths, ∀ w ∈ sizes,
      0 < l / w ∧ l / w * w = l ∧ l / w * (w / 8) = l / 8 ∧ l / w ≤ 256 := by decide
  exact h _ valid.1 _ valid.2.1

theorem scale_limit (a : Arguments) (op : Op) (valid : wellFormed a op) :
    count (a.length / a.size) a.pattern.toNat * a.factor ≤ 4096 := by
  have lim := Nat.le_trans (count_limit (a.length/a.size) a.pattern.toNat)
    (lanes a op valid).2.2.2
  exact Nat.mul_le_mul lim valid.2.2.2.2.1

def bits (c : Bool) (w : Nat) (v : Int) : Nat :=
  if c then (v % (↑(2^w : Nat) : Int)).toNat else (BitVec.ofInt w v).toNat

theorem bits_eq (w : Nat) (v : Int) : bits true w v = bits false w v :=
  (BitVec.toNat_ofInt v).symm

def integer (c u : Bool) (w n : Nat) : Int :=
  let v := BitVec.ofNat w n
  if u then v.toNat else if c then signRead w v.toNat else v.toInt

theorem integer_eq (u : Bool) (w n : Nat) : integer true u w n = integer false u w n := by
  simp only [integer,Bool.false_eq_true,↓reduceIte,signed_value]

def clamp (c u : Bool) (w : Nat) (v : Int) : Int :=
  let edge : Int := 2^(if u then w else w-1)
  let lo : Int := if u then 0 else -edge
  let hi := edge-1
  if c then (if v > hi then hi else if v < lo then lo else v)
  else min hi (max lo v)

theorem clamp_eq (u : Bool) (w : Nat) (v : Int) : clamp true u w v = clamp false u w v := by
  have h (n : Nat) : 0 < (2 : Int)^n := Int.pow_pos (by decide)
  cases u <;> simp only [clamp,Bool.false_eq_true,↓reduceIte]
  · have := h (w-1)
    repeat' first | split | omega
  · have := h w
    repeat' first | split | omega

def adjust (c sat sub u : Bool) (w x delta : Nat) :=
  let old := integer c (u || !sat) w x
  let value := if sub then old - (delta : Int) else old + (delta : Int)
  bits c w (if sat then clamp c u w value else value)

theorem adjust_eq (sat sub u : Bool) (w x delta : Nat) :
    adjust true sat sub u w x delta = adjust false sat sub u w x delta := by
  simp only [adjust,integer_eq,clamp_eq,bits_eq]

def low (c : Bool) (x pos w : Nat) :=
  if c then (x >>> pos) &&& (2^w-1) else x / 2^pos % 2^w

theorem low_eq (x pos w : Nat) : low true x pos w = low false x pos w := by
  simp [low,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]

def join (c : Bool) (w hi lo : Nat) :=
  if c then (hi <<< w) ||| lo else 2^w * hi + lo

theorem join_eq (w hi lo : Nat) (h : lo < 2^w) :
    join true w hi lo = join false w hi lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((hi <<< w) ||| lo).testBit i = (2^w * hi + lo).testBit i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_two_pow_mul_add _ h]
  by_cases t : i < w
  · simp [t, Nat.not_le.mpr t]
  · have q : w ≤ i := by omega
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) q))
    simp [t,q,z]

/-- Increasing element stores into a temporary with arbitrary initial contents. -/
def fill (cell seed : Nat → Nat) : Nat → Nat → Nat
  | 0 => seed
  | n+1 => fun i => if i = n then cell n else fill cell seed n i

theorem fill_eq (cell seed : Nat → Nat) (n i : Nat) :
    fill cell seed n i = if i < n then cell i else seed i := by
  induction n with
  | zero => simp [fill]
  | succ n ih =>
    by_cases eq : i = n
    · simp [fill,eq]
    · have h : i < n+1 ↔ i < n := by omega
      simp only [fill,eq,↓reduceIte,ih,h]

def packedLanes (c : Bool) (w : Nat) (read : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => join c (n*w) (read n % 2^w) (packedLanes c w read n)

theorem fits (w : Nat) (read : Nat → Nat) (n : Nat) :
    packedLanes false w read n < 2^(n*w) := by
  induction n with
  | zero => simp [packedLanes]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.pow_add,packedLanes]
    change 2^(n*w) * (read n % 2^w) + packedLanes false w read n < _
    have step := Nat.mul_le_mul_left (2^(n*w))
      (Nat.mod_lt (read n) (Nat.two_pow_pos w))
    rw [Nat.mul_succ] at step
    omega

theorem pack_eq (w : Nat) (a b : Nat → Nat) (n : Nat) (same : ∀ i < n, a i = b i) :
    packedLanes true w a n = packedLanes false w b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packedLanes,packedLanes,same n (by omega),ih (fun i h => same i (by omega)),
        join_eq _ _ _ (fits w b n)]

def commit (c keep : Bool) (old n w : Nat) (read seed : Nat → Nat) :=
  let value := if c then packedLanes true w (fill read seed n) n
               else packedLanes false w read n
  if c then join true (n*w) (old >>> (n*w)) value
  else if keep then join false (n*w) (old / 2^(n*w)) value else value

theorem committed (old n w : Nat) (read seed initial : Nat → Nat) :
    commit true false old n w read seed = commit false true old n w read initial := by
  have h : ∀ i < n, fill read seed n i = read i := by
    intro i lt
    rw [fill_eq,if_pos lt]
  simp only [commit,Bool.false_eq_true,↓reduceIte,pack_eq _ _ _ n h,
    Nat.shiftRight_eq_div_pow,join_eq _ _ _ (fits w read n)]

theorem preserves_upper (old n w : Nat) (read seed : Nat → Nat) :
    commit true false old n w read seed / 2^(n*w) = old / 2^(n*w) := by
  rw [committed old n w read seed seed]
  simp only [commit,join,Bool.false_eq_true,↓reduceIte]
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (fits w read n),Nat.zero_add]

#print axioms count_limit
#print axioms lanes
#print axioms scale_limit
#print axioms bits_eq
#print axioms integer_eq
#print axioms clamp_eq
#print axioms adjust_eq
#print axioms low_eq
#print axioms join_eq
#print axioms fill_eq
#print axioms fits
#print axioms pack_eq
#print axioms committed
#print axioms preserves_upper


def update (bank : Nat → Nat) (d x : Nat) : Nat → Nat :=
  fun i => if i = d then x else bank i

def writeX (s : State) (d v : Nat) :=
  if d = 31 then s else { s with x := update s.x d v }

def scalar (c sat sub : Bool) (a : Arguments) (s : State) (delta : Nat) :=
  let w := if sat then a.scalarWidth else 64
  let x := if a.dest = 31 then 0 else s.x a.dest
  let r := adjust c sat sub a.unsigned w x delta
  writeX s a.dest (if sat then bits c 64 (integer c a.unsigned w r) else r)

theorem scalar_eq (sat sub : Bool) (a : Arguments) (s : State) (d : Nat) :
    scalar true sat sub a s d = scalar false sat sub a s d := by
  simp only [scalar,adjust_eq,integer_eq,bits_eq]

theorem zero_register (sat sub c : Bool) (a : Arguments) (s : State) (d : Nat)
    (zero : a.dest = 31) : scalar c sat sub a s d = s := by
  simp [scalar,writeX,zero]

def vector (c keep sat sub : Bool) (a : Arguments) (s : State) (delta : Nat)
    (seed : Nat → Nat) :=
  let input := s.z a.dest
  let read := fun i =>
    let old := low c input (i*a.size) a.size
    adjust c sat sub a.unsigned a.size old delta
  let result := commit c keep input (a.length/a.size) a.size read seed
  { s with z := update s.z a.dest result }

theorem vector_eq (sat sub : Bool) (a : Arguments) (s : State) (d : Nat)
    (left right : Nat → Nat) :
    vector true false sat sub a s d right = vector false true sat sub a s d left := by
  simp only [vector,low_eq,adjust_eq]
  rw [committed _ _ _ _ right left]

def predicateCell (k i : Nat) := if i < k then 1 else 0

theorem active (k n : Nat) (lim : k ≤ n) :
    (∃ i < n, predicateCell k i = 1) ↔ k ≠ 0 := by
  constructor
  · rintro ⟨i,h,e⟩
    simp [predicateCell] at e
    omega
  · intro h
    exact ⟨0,by omega,if_pos (by omega)⟩

/-- Both inputs of PredTest are the same predicate. The first and
last active elements, when present, each hold one. -/
def flags (c : Bool) (k : Nat) : Bool × Bool × Bool × Bool :=
  let any := decide (k ≠ 0)
  if c then
    let packed := if any then 8 else 6
    (packed.testBit 3,packed.testBit 2,packed.testBit 1,packed.testBit 0)
  else (any,!any,!any,false)

theorem flags_eq (k : Nat) : flags true k = flags false k := by
  unfold flags
  cases decide (k ≠ 0) <;> rfl

def predicate (c keep : Bool) (a : Arguments) (s : State) (k : Nat)
    (seed : Nat → Nat) :=
  let input := s.p a.dest
  let value := commit c keep input (a.length/a.size) (a.size/8) (predicateCell k) seed
  { s with p := update s.p a.dest value
           nzcv := if a.setFlags then flags c k else s.nzcv }

theorem predicate_eq (a : Arguments) (s : State) (k : Nat) (left right : Nat → Nat) :
    predicate true false a s k right = predicate false true a s k left := by
  simp only [predicate,flags_eq]
  rw [committed _ _ _ _ right left]

def effect (c keep : Bool) (a : Arguments) (s : State) (k : Nat) (seed : Nat → Nat) :
    Op → State
  | .count => writeX s a.dest (bits c 64 (↑(k*a.factor) : Int))
  | .add => scalar c false false a s (k*a.factor)
  | .sub => scalar c false true a s (k*a.factor)
  | .qadd => scalar c true false a s (k*a.factor)
  | .qsub => scalar c true true a s (k*a.factor)
  | .zadd => vector c keep false false a s (k*a.factor) seed
  | .zsub => vector c keep false true a s (k*a.factor) seed
  | .zqadd => vector c keep true false a s (k*a.factor) seed
  | .zqsub => vector c keep true true a s (k*a.factor) seed
  | .pred => predicate c keep a s k seed

theorem effect_eq (a : Arguments) (s : State) (op : Op) (k : Nat) (left right : Nat → Nat) :
    effect true false a s k right op = effect false true a s k left op := by
  cases op <;> simp only [effect,bits_eq,scalar_eq,vector_eq _ _ _ _ _ left right,
    predicate_eq _ _ _ left right]

theorem untouched (a : Arguments) (s : State) (op : Op) (k : Nat) (seed : Nat → Nat)
    (i : Nat) (other : i ≠ a.dest) :
    let t := effect true false a s k seed op
    t.x i = s.x i ∧ t.z i = s.z i ∧ t.p i = s.p i := by
  cases op <;> by_cases hz : a.dest = 31 <;>
    simp [effect,scalar,vector,predicate,writeX,update,hz,other] <;> simp_all

/-- The caller supplies the state *after* the common enable check,
including any trap effects. No subsequent transfer follows a trap. -/
inductive Outcome (ε : Type) where
  | done (s : State)
  | trapped (e : ε) (s : State)

def run {ε : Type} (c keep : Bool) (op : Op) (a : Arguments) (seed : Nat → Nat)
    (reply : Option Nat) : Outcome ε → Option (Outcome ε)
  | .trapped e s => some (.trapped e s)
  | .done s => reply.map (fun n => .done (effect c keep a s n seed op))

theorem refinement {ε : Type} (op : Op) (a : Arguments) (left right : Nat → Nat)
    (before : Outcome ε) (p q : Option Nat)
    (hs : p = some (count (a.length/a.size) a.pattern.toNat)) (hc : q = p) :
    ∃ after,
      run false true op a left p before = some after ∧
      run true false op a right q before = some after := by
  rw [hc,hs]
  cases before with
  | trapped e s => exact ⟨.trapped e s,rfl,rfl⟩
  | done s =>
    exact ⟨_,rfl,congrArg (fun z => some (Outcome.done z)) (effect_eq _ _ _ _ left right)⟩

#print axioms scalar_eq
#print axioms zero_register
#print axioms vector_eq
#print axioms active
#print axioms flags_eq
#print axioms predicate_eq
#print axioms effect_eq
#print axioms untouched
#print axioms refinement
end NiuePay.InnerEffects
