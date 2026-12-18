import Lean

/- Independent model of the Sumeragi bitmap specification. Bytes are
   initialized and the natural-number length bounds every observed read.
   This argument assumes the bit operations and mathematical arithmetic.
   It does not connect the model to generated code or verify signatures. -/
namespace SignerBitmap

abbrev Bitmap := Nat → Fin 256

-- The byte recurrence and prefix sum in the source specification.
def popcount (x : Nat) : Nat :=
  if h : 0 < x then popcount (x / 2) + x % 2 else 0
termination_by x
decreasing_by omega

def votes (b : Bitmap) : Nat → Nat
  | 0 => 0
  | used + 1 => votes b used + popcount (b used).val

def canonical (b : Bitmap) (n used len : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 1024 ∧ used = (n + 7) / 8 ∧ 0 < used ∧ used ≤ len ∧
  (n % 8 = 0 ∨ (b (used - 1)).val >>> (n % 8) = 0) ∧
  votes b used = n - (n - 1) / 3

-- Independently scan seats in ascending order, low bit first in each byte.
def seat (b : Bitmap) (k : Nat) : Nat :=
  ((b (k / 8)).val >>> (k % 8)) % 2

def seats (b : Bitmap) : Nat → Nat
  | 0 => 0
  | k + 1 => seats b k + seat b k

theorem pop_step (x : Nat) : popcount x = popcount (x / 2) + x % 2 := by
  by_cases pos : 0 < x
  · rw [popcount, dif_pos pos]
  · have : x = 0 := by omega
    simp [this]

-- The scanned seats plus the unscanned high bits account for the whole byte.
theorem block (b : Bitmap) (j w : Nat) (width : w ≤ 8) :
    seats b (8 * j + w) + popcount ((b j).val >>> w) =
      seats b (8 * j) + popcount (b j).val := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have prev := ih (by omega)
    rw [pop_step ((b j).val >>> w)] at prev
    rw [← Nat.add_assoc, seats, seat, show (8 * j + w) / 8 = j by omega,
        show (8 * j + w) % 8 = w by omega, Nat.shiftRight_succ]
    omega

theorem whole_bytes (b : Bitmap) (used : Nat) : votes b used = seats b (8 * used) := by
  induction used with
  | zero => rfl
  | succ j ih =>
    have whole := block b j 8 (by decide)
    rw [Nat.shiftRight_eq_zero _ 8 (b j).isLt, show popcount 0 = 0 by rw [popcount]; decide,
        Nat.add_zero] at whole
    rw [votes, ih, Nat.mul_succ, whole]

-- If all bits at or above the end are zero, the remaining quotient vanishes
-- precisely when every bit from the start to the end is also zero.
theorem zero_high (x start count : Nat) (bound : x >>> (start + count) = 0) :
    x >>> start = 0 ↔ ∀ k, start ≤ k → k < start + count → (x >>> k) % 2 = 0 := by
  induction count generalizing start with
  | zero => exact ⟨fun _ _ _ _ => by omega, fun _ => bound⟩
  | succ count ih =>
    have rest := ih (start + 1) (by rw [show start + 1 + count = start + (count + 1) by omega]; exact bound)
    rw [Nat.shiftRight_succ] at rest
    constructor
    · intro h k lo hi
      by_cases e : k = start
      · rw [e, h]
      · exact rest.mp (by omega) k (by omega) (by omega)
    · intro h
      have bit := h start (by omega) (by omega)
      have high := rest.mpr fun k lo hi => h k (by omega) (by omega)
      omega

theorem spare_bits (b : Bitmap) (n used : Nat) (width : used = (n + 7) / 8) :
    (n % 8 = 0 ∨ (b (used - 1)).val >>> (n % 8) = 0) ↔
      ∀ k, n ≤ k → k < 8 * used → seat b k = 0 := by
  by_cases aligned : n % 8 = 0
  · exact ⟨fun _ _ _ _ => by omega, fun _ => Or.inl aligned⟩
  rw [or_iff_right aligned]
  have sum : n % 8 + (8 - n % 8) = 8 := by omega
  have high := zero_high (b (used - 1)).val (n % 8) (8 - n % 8)
    (by rw [sum]; exact Nat.shiftRight_eq_zero _ 8 (b (used - 1)).isLt)
  rw [sum] at high
  rw [high]
  constructor
  · intro h k lo hi
    rw [seat, show k / 8 = used - 1 by omega]
    exact h (k % 8) (by omega) (by omega)
  · intro h k lo hi
    have bit := h (8 * (used - 1) + k) (by omega) (by omega)
    rw [seat, show (8 * (used - 1) + k) / 8 = used - 1 by omega,
        show (8 * (used - 1) + k) % 8 = k by omega] at bit
    exact bit

theorem truncate (b : Bitmap) (n endPos : Nat) (le : n ≤ endPos)
    (zero : ∀ k, n ≤ k → k < endPos → seat b k = 0) : seats b endPos = seats b n := by
  induction endPos with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases last : n = k + 1
    · rw [last]
    · rw [seats, zero k (by omega) (by omega), Nat.add_zero]
      exact ih (by omega) (fun i lo hi => zero i lo (by omega))

-- The separate signer_bit contract includes a byte bound and a low-bit mask.
def signerBit (b : Bitmap) (len k : Nat) : Bool :=
  decide (k / 8 < len ∧ (((b (k / 8)).val >>> (k % 8)) &&& 1) = 1)

theorem count_seats (b : Bitmap) (n len : Nat) (room : n ≤ 8 * len) :
    seats b n = (List.range n).countP (signerBit b len) := by
  induction n with
  | zero => simp [seats]
  | succ k ih =>
    rw [seats, List.range_succ, List.countP_append, List.countP_singleton, ih (by omega)]
    have fits : k / 8 < len := by omega
    simp only [signerBit, fits, true_and, Nat.and_one_is_mod, decide_eq_true_eq, seat]
    split <;> omega

theorem quorum (n : Nat) (positive : 1 ≤ n) :
    n - (n - 1) / 3 = 2 * n / 3 + 1 := by omega

theorem canonical_exact (b : Bitmap) (n used len : Nat) :
    canonical b n used len ↔
      1 ≤ n ∧ n ≤ 1024 ∧ 8 * (used - 1) < n ∧ n ≤ 8 * used ∧ used ≤ len ∧
      (∀ k, n ≤ k → k < 8 * used → seat b k = 0) ∧
      (List.range n).countP (signerBit b len) = 2 * n / 3 + 1 := by
  constructor
  · rintro ⟨pos, cap, width, _, room, spare, count⟩
    have zero := (spare_bits b n used width).mp spare
    rw [whole_bytes, truncate b n _ (by omega) zero, count_seats b n len (by omega),
        quorum _ pos] at count
    exact ⟨pos, cap, by omega, by omega, room, zero, count⟩
  · rintro ⟨pos, cap, lo, hi, room, zero, count⟩
    have width : used = (n + 7) / 8 := by omega
    refine ⟨pos, cap, width, by omega, room, (spare_bits b n used width).mpr zero, ?_⟩
    rw [whole_bytes, truncate b n _ hi zero, count_seats b n len (by omega), quorum _ pos, count]

end SignerBitmap
