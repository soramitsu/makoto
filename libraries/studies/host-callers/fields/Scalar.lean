import Lean

/- Integer model of the scalar operations in edwards.spec.mkt.
   The bit order, packed limbs, bit selection and column equations are
   model inputs. This file does not import the compiler or its rules. -/
namespace EdwardsScalar

def order : Int := 2 ^ 252 + 27742317777372353535851937790883648493

-- ORDER32, with the three zero limbs before the most significant word.
theorem radix_order : order = 0x5cf5d3ed + 2 ^ 32 * (0x5812631a +
    2 ^ 32 * (0xa2f79cd6 + 2 ^ 32 * (0x14def9de + 2 ^ 128 * 0x10000000))) := by
  decide

def base : Int := 4294967296

-- Model wrapping subtraction and extraction of the high bit of a u64.
def wrapped (a b borrow : Int) : Int := (a - b - borrow) % 18446744073709551616
def high (x : Int) : Int := x / 9223372036854775808

theorem column_difference {a b borrow : Int}
    (ha : 0 ≤ a ∧ a < base) (hb : 0 ≤ b ∧ b < base) (hc : 0 ≤ borrow ∧ borrow ≤ 1) :
    let w := wrapped a b borrow
    0 ≤ high w ∧ high w ≤ 1 ∧ a - b - borrow = w % base - base * high w := by
  dsimp only [base, wrapped, high] at *
  omega

-- Return the packed low words and the final borrow.
def difference : Nat → Int → Int → Int → Int × Int
  | 0, _, _, c => (0, c)
  | n + 1, x, y, c =>
    let d := wrapped (x % base) (y % base) c
    let rest := difference n (x / base) (y / base) (high d)
    (d % base + base * rest.1, rest.2)

theorem difference_exact (n : Nat) (x y c : Int)
    (hx : 0 ≤ x ∧ x < base ^ n) (hy : 0 ≤ y ∧ y < base ^ n)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    let r := difference n x y c
    0 ≤ r.1 ∧ r.1 < base ^ n ∧ 0 ≤ r.2 ∧ r.2 ≤ 1 ∧
    x - y - c = r.1 - base ^ n * r.2 := by
  induction n generalizing x y c with
  | zero =>
    simp only [difference, Int.pow_zero] at *
    omega
  | succ n ih =>
    let d := wrapped (x % base) (y % base) c
    have h : 0 ≤ high d ∧ high d ≤ 1 ∧
        x % base - y % base - c = d % base - base * high d :=
      column_difference (by unfold base; omega) (by unfold base; omega) hc
    rw [Int.pow_succ, Int.mul_comm] at hx hy
    have rest := ih (x / base) (y / base) (high d)
      (by unfold base at *; omega) (by unfold base at *; omega) ⟨h.1, h.2.1⟩
    dsimp only at rest
    dsimp only [difference]
    rw [Int.pow_succ, Int.mul_comm (base ^ n), Int.mul_assoc]
    dsimp only [d, base] at *
    omega

def advance (r b : Int) : Int :=
  let x := 2 * r + b
  let d := difference 8 x order 0
  if d.2 = 0 then d.1 else x

theorem advance_exact (r b : Int) (hr : 0 ≤ r ∧ r < order) (hb : 0 ≤ b ∧ b ≤ 1) :
    advance r b = (2 * r + b) % order := by
  have h := difference_exact 8 (2 * r + b) order 0
    (by unfold base order at *; omega) (by decide) (by decide)
  dsimp only [advance]
  dsimp only at h
  unfold base order at *
  split <;> omega

-- In a little-endian list the tail is the more significant prefix.
def scan (step : Int → Int → Int) : List Bool → Int
  | [] => 0
  | b :: bs => step (scan step bs) (if b then 1 else 0)

-- In particular the result holds for all 512 input bits. Twice any
-- canonical residue plus one bit fits the eight-word subtraction above.
theorem reduction (bits : List Bool) :
    scan advance bits = scan (fun r b => 2 * r + b) bits % order := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    dsimp only [scan]
    rw [ih, advance_exact _ _ (by unfold order; omega) (by split <;> decide)]
    unfold order
    omega

-- One byte of c, a carry, and at most 32 products contribute to a
-- column. The term list omits the zeroes at public out-of-range offsets.
def terms : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + terms rest

theorem terms_bound (xs : List (Int × Int))
    (h : ∀ p ∈ xs, (0 ≤ p.1 ∧ p.1 < 256) ∧ (0 ≤ p.2 ∧ p.2 < 256)) :
    0 ≤ terms xs ∧ terms xs ≤ 65025 * (xs.length : Int) := by
  induction xs with
  | nil => simp [terms]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have ⟨ha, hb⟩ := h (a, b) (by simp)
    dsimp only at ha hb
    have lower := Int.mul_nonneg ha.1 hb.1
    have upper := Int.mul_le_mul (show a ≤ 255 by omega) (show b ≤ 255 by omega)
      hb.1 (by decide)
    have tail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [terms, List.length_cons]
    omega

theorem column_bound (xs : List (Int × Int)) (len : xs.length ≤ 32)
    (h : ∀ p ∈ xs, (0 ≤ p.1 ∧ p.1 < 256) ∧ (0 ≤ p.2 ∧ p.2 < 256))
    (c carry : Int) (hc : 0 ≤ c ∧ c < 256) (hi : 0 ≤ carry ∧ carry ≤ 8191) :
    let x := terms xs + c + carry
    0 ≤ x ∧ x < 2 ^ 21 ∧ 0 ≤ x / 256 ∧ x / 256 ≤ 8191 ∧
    x = x % 256 + 256 * (x / 256) := by
  have total := terms_bound xs h
  dsimp only
  omega

theorem product_fits (a b c : Int)
    (ha : 0 ≤ a ∧ a < 2 ^ 256) (hb : 0 ≤ b ∧ b < 2 ^ 256) (hc : 0 ≤ c ∧ c < 2 ^ 256) :
    0 ≤ a * b + c ∧ a * b + c < 2 ^ 512 := by
  have lower := Int.mul_nonneg ha.1 hb.1
  have upper := Int.mul_le_mul (show a ≤ 2 ^ 256 - 1 by omega)
    (show b ≤ 2 ^ 256 - 1 by omega) hb.1 (by decide)
  omega

-- The middle thirty bytes are full iff their sum is 7650. The top bit
-- is the sign of x, independent of the y-coordinate being reduced.
theorem canonical_encoding (encoded sum : Int)
    (width : 0 ≤ encoded ∧ encoded < 2 ^ 256)
    (bound : 0 ≤ sum ∧ sum ≤ 7650)
    (full : sum = 7650 ↔ encoded / 256 % (2 ^ 240) = 2 ^ 240 - 1) :
    let y := encoded % 2 ^ 255
    let sign := encoded / 2 ^ 255
    let flag := (sum + y / 2 ^ 248 + (y % 256 + 19) / 256) / 7778
    let out := y % 256 - 237 * flag + 256 * (y / 256) * (1 - flag) + sign * 2 ^ 255
    0 ≤ out ∧ out < 2 ^ 256 ∧ out / 2 ^ 255 = sign ∧
    out = y % (2 ^ 255 - 19) + sign * 2 ^ 255 := by
  let y := encoded % 2 ^ 255
  let flag := (sum + y / 2 ^ 248 + (y % 256 + 19) / 256) / 7778
  have split : (flag = 0 ∧ y < 2 ^ 255 - 19) ∨ (flag = 1 ∧ 2 ^ 255 - 19 ≤ y) := by
    dsimp only [flag, y]
    omega
  dsimp only
  rcases split with ⟨h, range⟩ | ⟨h, range⟩ <;>
    dsimp only [flag, y] at h <;> rw [h] <;>
    simp only [Int.sub_self, Int.sub_zero, Int.mul_zero, Int.mul_one] <;>
    dsimp only [y] at range <;> omega

-- Zero extension implements the out-of-range case of a column term.
def digit : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => digit xs n

def value : List Int → Int
  | [] => 0
  | x :: xs => x + 256 * value xs

def pack : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + 256 * pack n (fun k => f (k+1))

theorem pack_zero (n : Nat) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [pack, ih]

theorem pack_digits (xs : List Int) (n : Nat) (h : xs.length ≤ n) :
    pack n (digit xs) = value xs := by
  induction xs generalizing n with
  | nil =>
    have e : digit [] = fun _ => 0 := by funext k; simp [digit]
    rw [e, pack_zero, value]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      simp only [pack, digit, value, ih n (by omega)]

theorem pack_add (n : Nat) (f g : Nat → Int) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    omega

theorem pack_scale (n : Nat) (x : Int) (f : Nat → Int) :
    pack n (fun i => x * f i) = x * pack n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)), Int.mul_add x, Int.mul_left_comm x 256]

def shifted (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => f n

-- The k-th coefficient contains a[0]*b[k], a[1]*b[k-1], and so on.
def convolution : List Int → List Int → Nat → Int
  | [], _ => fun _ => 0
  | x :: xs, b => fun k => x * digit b k + shifted (convolution xs b) k

theorem convolution_exact (a b : List Int) (n : Nat) (h : a.length + b.length ≤ n) :
    pack n (convolution a b) = value a * value b := by
  induction a generalizing n with
  | nil => simp [convolution, pack_zero, value]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [convolution, pack_add _ (fun k => x * digit b k) (shifted (convolution xs b)),
          pack_scale, pack_digits b _ (by omega)]
      have shift : pack (n+1) (shifted (convolution xs b)) = 256 * (value xs * value b) := by
        simp only [pack, shifted, Int.zero_add, ih n (by omega)]
      rw [shift, value, Int.add_mul, Int.mul_assoc]

-- Split each column including the incoming carry. Return the low bytes
-- packed as an integer, and the carry beyond the last column.
def digits : Nat → (Nat → Int) → Int → Int × Int
  | 0, _, c => (0, c)
  | n + 1, f, c =>
    let x := f 0 + c
    let rest := digits n (fun k => f (k+1)) (x / 256)
    (x % 256 + 256 * rest.1, rest.2)

theorem digits_exact (n : Nat) (f : Nat → Int) (c : Int) :
    let d := digits n f c
    0 ≤ d.1 ∧ d.1 < 256 ^ n ∧ pack n f + c = d.1 + 256 ^ n * d.2 := by
  induction n generalizing f c with
  | zero => simp [digits, pack]
  | succ n ih =>
    have step := ih (fun k => f (k+1)) ((f 0 + c) / 256)
    dsimp only at step
    dsimp only [digits, pack]
    rw [Int.pow_succ, Int.mul_comm (256 ^ n), Int.mul_assoc]
    omega

theorem byte_bound (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x ∧ x < 256) :
    0 ≤ value xs ∧ value xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have digit_width := h x (by simp)
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [value, List.length_cons, Int.pow_succ]
    omega

-- A maximal sum is equivalent to every byte of the packed word being full.
theorem sum_bound (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x ∧ x < 256) :
    0 ≤ xs.sum ∧ xs.sum ≤ 255 * xs.length ∧
    (xs.sum = 255 * xs.length ↔ value xs = 256 ^ xs.length - 1) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have width := h x (by simp)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, value, List.length_cons, Int.pow_succ]
    omega

-- The implementation tests the middle thirty bytes by their sum. Derive
-- the inputs to canonical_encoding from the bytes, including both signs.
theorem fold_bytes (lo hi : Int) (middle : List Int) (len : middle.length = 30)
    (low : 0 ≤ lo ∧ lo < 256) (top : 0 ≤ hi ∧ hi < 256)
    (width : ∀ x ∈ middle, 0 ≤ x ∧ x < 256) :
    let encoded := lo + 256 * value middle + 2 ^ 248 * hi
    let y := encoded % 2 ^ 255
    let flag := (middle.sum + hi % 128 + (lo + 19) / 256) / 7778
    let out := lo - 237 * flag + 256 * (y / 256) * (1 - flag) + hi / 128 * 2 ^ 255
    0 ≤ out ∧ out < 2 ^ 256 ∧ out / 2 ^ 255 = hi / 128 ∧
    out = y % (2 ^ 255 - 19) + hi / 128 * 2 ^ 255 := by
  have bounds := sum_bound middle width
  have packed := byte_bound middle width
  rw [len] at bounds packed
  let encoded := lo + 256 * value middle + 2 ^ 248 * hi
  have range : 0 ≤ encoded ∧ encoded < 2 ^ 256 := by unfold encoded; omega
  have mid : encoded / 256 % (2 ^ 240) = value middle := by unfold encoded; omega
  have sign : encoded / 2 ^ 255 = hi / 128 := by unfold encoded; omega
  have first : encoded % 2 ^ 255 % 256 = lo := by unfold encoded; omega
  have last : encoded % 2 ^ 255 / 2 ^ 248 = hi % 128 := by unfold encoded; omega
  have result := canonical_encoding encoded middle.sum range (by omega) (by rw [mid]; omega)
  dsimp only at result
  rw [first, last, sign] at result
  exact result

def bits : Nat → Int → List Bool
  | 0, _ => []
  | n + 1, x => decide (x % 2 = 1) :: bits n (x / 2)

theorem read_bits (n : Nat) (x : Int) (h : 0 ≤ x ∧ x < 2 ^ n) :
    scan (fun r b => 2 * r + b) (bits n x) = x := by
  induction n generalizing x with
  | zero => simp [bits, scan] at *; omega
  | succ n ih =>
    rw [Int.pow_succ] at h
    simp only [bits, scan, ih (x/2) (by omega), decide_eq_true_eq]
    split <;> omega

-- The 64th output byte absorbs the last carry. No high part is
-- discarded before reducing the resulting 512 bits.
theorem multiply_add (a b c : List Int)
    (ha : a.length = 32) (hb : b.length = 32) (hc : c.length = 32)
    (wa : ∀ x ∈ a, 0 ≤ x ∧ x < 256) (wb : ∀ x ∈ b, 0 ≤ x ∧ x < 256)
    (wc : ∀ x ∈ c, 0 ≤ x ∧ x < 256) :
    let d := digits 64 (fun k => convolution a b k + digit c k) 0
    d.2 = 0 ∧ scan advance (bits 512 d.1) = (value a * value b + value c) % order := by
  have ra := byte_bound a wa
  have rb := byte_bound b wb
  have rc := byte_bound c wc
  rw [ha] at ra
  rw [hb] at rb
  rw [hc] at rc
  have bound := product_fits _ _ _ ra rb rc
  have result := digits_exact 64 (fun k => convolution a b k + digit c k) 0
  dsimp only at result
  rw [pack_add 64 (convolution a b) (digit c), convolution_exact _ _ _ (by omega),
      pack_digits _ _ (by omega)] at result
  dsimp only
  have nocarry : (digits 64 (fun k => convolution a b k + digit c k) 0).2 = 0 := by omega
  refine ⟨nocarry, ?_⟩
  rw [reduction, read_bits _ _ (by omega)]
  rw [nocarry, Int.mul_zero, Int.add_zero, Int.add_zero] at result
  rw [result.2.2]

end EdwardsScalar
