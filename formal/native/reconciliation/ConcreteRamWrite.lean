import ConcreteRamRead

namespace NiuePay.ConcreteRam
set_option autoImplicit false

/- write_ram takes the low byte first, then divides the nonnegative
   payload by 2^8 before continuing at the next address. -/
def writeLoop (m : Memory) (a : Address) : Nat → Nat → Memory × List Access
  | 0, _ => (m,[])
  | n+1, x =>
    let byte := BitVec.ofNat 8 x
    let tail := writeLoop (put m a byte) (a+1) n (x >>> 8)
    (tail.1, .write a byte :: tail.2)

def writeTrace (a : Address) (n x : Nat) :=
  (List.range n).map fun i => Access.write (loc a i) (digit x i)

theorem digitNext (x i : Nat) : digit x (i+1) = digit (x >>> 8) i := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ' (m := 256)]

theorem digitZero (x : Nat) : digit x 0 = BitVec.ofNat 8 x := by simp [digit]

theorem writeOrder (m : Memory) (a : Address) (n x : Nat) :
    (writeLoop m a n x).2 = writeTrace a n x := by
  induction n generalizing m a x with
  | zero => rfl
  | succ n ih =>
    simp only [writeLoop,ih]
    simp [writeTrace,List.range_succ_eq_map,locZero,digitZero,locNext,digitNext,
          Function.comp_def]

theorem writeReplay (m : Memory) (a : Address) (n x : Nat) :
    replay m (writeLoop m a n x).2 = some (writeLoop m a n x).1 := by
  induction n generalizing m a x with
  | zero => rfl
  | succ n ih => simp [writeLoop,replay,ih]

theorem writeLast (m : Memory) (a : Address) (n x : Nat) :
    (writeLoop m a (n+1) x).1 = put (writeLoop m a n x).1 (loc a n) (digit x n) := by
  induction n generalizing m a x with
  | zero => simp [writeLoop,locZero,digitZero]
  | succ n ih =>
    rw [locNext,digitNext]
    exact ih (put m a (BitVec.ofNat 8 x)) (a+1) (x >>> 8)

theorem unchanged (m : Memory) (a p : Address) (n x : Nat)
    (outside : ∀ i, i < n → p ≠ loc a i) :
    (writeLoop m a n x).1 p = m p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [writeLast,put,if_neg (outside n (by omega))]
    exact ih (fun i h => outside i (by omega))

theorem written (m : Memory) (a : Address) (n x i : Nat)
    (size : n ≤ 2^64) (lt : i < n) :
    (writeLoop m a n x).1 (loc a i) = digit x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writeLast,put]
    by_cases last : i = n
    · simp [last]
    · rw [if_neg (noAlias a (by omega) (by omega))]
      exact ih (by omega) (by omega)

theorem roundTrip (m : Memory) (a : Address) (n x : Nat) (size : n ≤ 2^64) :
    (readLoop (writeLoop m a n x).1 a n 0).1 = x % 256^n := by
  rw [readValue,Nat.mul_zero,Nat.zero_add]
  exact unpackDigits _ _ _ _ (written m a n x · size)

theorem exactRoundTrip (m : Memory) (a : Address) (n x : Nat)
    (size : n ≤ 2^64) (fits : x < 256^n) :
    (readLoop (writeLoop m a n x).1 a n 0).1 = x := by
  rw [roundTrip m a n x size,Nat.mod_eq_of_lt fits]

theorem roundTripTrace (m : Memory) (a : Address) (n x : Nat) :
    replay m (writeTrace a n x ++ readTrace (writeLoop m a n x).1 a n) =
      some (writeLoop m a n x).1 := by
  rw [appendReplay,← writeOrder m,writeReplay,← readOrder _ _ _ 0]
  exact readReplay _ _ _ _

#print axioms digitNext
#print axioms writeOrder
#print axioms writeReplay
#print axioms writeLast
#print axioms unchanged
#print axioms written
#print axioms roundTrip
#print axioms exactRoundTrip
#print axioms roundTripTrace
end NiuePay.ConcreteRam
