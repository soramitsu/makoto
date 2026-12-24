import ConcreteRam

namespace NiuePay.ConcreteRam
set_option autoImplicit false

/- The specification numbers bytes from the least significant one.
   The loop starts at n-1 and shifts the growing accumulator left. -/
def little (m : Memory) (a : Address) : Nat → Nat
  | 0 => 0
  | n+1 => little m a n + 256^n * (m (loc a n)).toNat

def readLoop (m : Memory) (a : Address) : Nat → Nat → Nat × List Access
  | 0, acc => (acc,[])
  | n+1, acc =>
    let p := loc a n
    let byte := m p
    let tail := readLoop m a n ((acc <<< 8) + byte.toNat)
    (tail.1, .read p byte :: tail.2)

def readTrace (m : Memory) (a : Address) (n : Nat) :=
  (List.range n).reverse.map fun i => Access.read (loc a i) (m (loc a i))

theorem readOrder (m : Memory) (a : Address) (n acc : Nat) :
    (readLoop m a n acc).2 = readTrace m a n := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [readLoop,ih]
    simp [readTrace,List.range_succ]

theorem readValue (m : Memory) (a : Address) (n acc : Nat) :
    (readLoop m a n acc).1 = 256^n * acc + little m a n := by
  induction n generalizing acc with
  | zero => simp [readLoop,little]
  | succ n ih =>
    simp only [readLoop,ih,little,Nat.shiftLeft_eq,Nat.pow_succ,Nat.mul_add]
    change 256^n * (acc * 256) + _ + _ = _
    rw [Nat.mul_comm acc, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (_ * (m _).toNat)]

theorem readReplay (m : Memory) (a : Address) (n acc : Nat) :
    replay m (readLoop m a n acc).2 = some m := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [readLoop,replay,ih]

theorem littleBound (m : Memory) (a : Address) (n : Nat) :
    little m a n < 256^n := by
  induction n with
  | zero => simp [little]
  | succ n ih =>
    have small : (m (loc a n)).toNat < 256 := (m (loc a n)).isLt
    have left := Nat.add_lt_add_right ih (256^n * (m (loc a n)).toNat)
    have right := Nat.mul_le_mul_left (256^n) small
    rw [little,Nat.pow_succ]
    rw [Nat.mul_succ,Nat.add_comm] at right
    exact Nat.lt_of_lt_of_le left right

/- The fast implementation has a machine-sized accumulator. -/
def fastLoop (m : Memory) (a : Address) : Nat → BitVec 64 → BitVec 64
  | 0, acc => acc
  | n+1, acc =>
    let byte := m (loc a n)
    fastLoop m a n ((acc <<< 8) + byte.setWidth 64)

theorem fastModulo (m : Memory) (a : Address) (n acc : Nat) :
    fastLoop m a n (BitVec.ofNat 64 acc) = BitVec.ofNat 64 (readLoop m a n acc).1 := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [fastLoop,readLoop,← ih,BitVec.ofNat_add]
    congr 2
    · rw [BitVec.toNat_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod]
    · rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem fastAgrees (m : Memory) (a : Address) (n : Nat) (bound : n ≤ 8) :
    (fastLoop m a n 0).toNat = little m a n := by
  have small : little m a n < 2^64 :=
    Nat.lt_of_lt_of_le (littleBound m a n) (Nat.pow_le_pow_right (by decide : 0 < 256) bound)
  have h := congrArg BitVec.toNat (fastModulo m a n 0)
  rw [BitVec.toNat_ofNat,readValue,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt small] at h
  exact h

theorem unpackDigits (m : Memory) (a : Address) (n x : Nat)
    (h : ∀ i, i < n → m (loc a i) = digit x i) :
    little m a n = x % 256^n := by
  induction n with
  | zero => simp [little, Nat.mod_one]
  | succ n ih =>
    rw [little, ih (fun i lt => h i (Nat.lt_succ_of_lt lt)), h n (by omega), digit,
        BitVec.toNat_ofNat, Nat.pow_succ 256, Nat.mod_mul (a := 256^n) (b := 256) (x := x)]

#print axioms readOrder
#print axioms readValue
#print axioms readReplay
#print axioms littleBound
#print axioms fastModulo
#print axioms fastAgrees
#print axioms unpackDigits
end NiuePay.ConcreteRam
