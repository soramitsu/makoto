import Std

/-! Identities for grouping CRC64-XZ accumulator residues in stream order.
The reflected bit recurrence defines advancement for both the scalar braid and
the 128-bit hardware folding coefficients. -/
namespace Makoto.Crc64

abbrev Word := BitVec 64

/-- One reflected bit of the wire polynomial. -/
def bitStep (s : Word) : Word :=
  (s >>> (1 : Nat)) ^^^ (if s.getLsbD 0 then 0xc96c5795d7870f42 else 0)

theorem bitStep_xor (s t : Word) : bitStep (s ^^^ t) = bitStep s ^^^ bitStep t := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  cases hs : s[0] <;> cases ht : t[0] <;>
    simp [Word, bitStep, hs, ht, BitVec.getLsbD_ushiftRight,
      Bool.xor_left_comm, Bool.xor_comm]

/-- Remainder after feeding n zero bits into an unfinished CRC register. -/
def advance : Nat → Word → Word
  | 0, s => s
  | n+1, s => bitStep (advance n s)

theorem advance_xor (n : Nat) (s t : Word) :
    advance n (s ^^^ t) = advance n s ^^^ advance n t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance, ih, bitStep_xor]

/-- Zero-byte advancement for a little-endian eight-byte input word. -/
def w (s : Word) : Word := advance 64 s

private theorem w_xor (s t : Word) : w (s ^^^ t) = w s ^^^ w t := advance_xor 64 s t

structure Group where
  a : Word
  b : Word
  c : Word
  d : Word

/-- In stream order, XOR each word into the register and advance it. -/
def sequential (s : Word) (g : Group) : Word :=
  w (w (w (w (s ^^^ g.a) ^^^ g.b) ^^^ g.c) ^^^ g.d)

private def stride (s : Word) : Word := w (w (w (w s)))

/-- Each lane advances by four words between its consecutive inputs. -/
def braided (s g : Group) : Group :=
  ⟨stride (s.a ^^^ g.a), stride (s.b ^^^ g.b), stride (s.c ^^^ g.c), stride (s.d ^^^ g.d)⟩

/-- The last four words resolve the interleaved states in stream order. -/
def finish (s g : Group) : Word :=
  w (w (w (w (s.a ^^^ g.a) ^^^ s.b ^^^ g.b) ^^^ s.c ^^^ g.c) ^^^ s.d ^^^ g.d)

private theorem push (s g h : Group) :
    finish (braided s g) h = sequential (finish s g) h := by
  simp only [finish, braided, sequential, stride, w_xor]
  ac_rfl

private theorem fold_push (s g : Group) (middle : List Group) (last : Group) :
    finish (middle.foldl braided (braided s g)) last =
      sequential (middle.foldl sequential (finish s g)) last := by
  induction middle generalizing s g with
  | nil => exact push s g last
  | cons next rest ih =>
    simp only [List.foldl_cons]
    rw [ih, push]

/-- For any initial CRC and any nonempty sequence of 32-byte groups, the
    four-way braid and its ordered finish equal the sequential stream update. -/
theorem braid_correct (s : Word) (groups : List Group) (last : Group) :
    finish (groups.foldl braided ⟨s, 0, 0, 0⟩) last =
      sequential (groups.foldl sequential s) last := by
  cases groups with
  | nil => simp [finish, sequential]
  | cons g rest =>
    simp only [List.foldl_cons, fold_push]
    simp [finish, sequential]


/-- Advancing two successive stretches of zero bits composes their lengths. -/
theorem advance_add (a b : Nat) (s : Word) : advance (a + b) s = advance b (advance a s) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg bitStep ih

private theorem advance_zero (n : Nat) : advance n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance, ih]; rfl

/-- Move a residue across a whole number of 16-byte blocks. -/
def blocks (n : Nat) (s : Word) : Word := advance (128 * n) s

private theorem blocks_commute (n : Nat) (s : Word) : blocks 1 (blocks n s) = blocks n (blocks 1 s) := by
  unfold blocks
  rw [← advance_add, ← advance_add, Nat.add_comm]

/-- Each entry denotes the CRC contribution of a 128-bit block at the end
of its own block. The initial CRC can be included in the first contribution. -/
def ordered (s : Word) (xs : List Word) : Word :=
  xs.foldl (fun acc x => blocks 1 acc ^^^ x) s

private theorem zero_word_xor (s : Word) : (0 : Word) ^^^ s = s := by simp [Word]
private theorem word_xor_zero (s : Word) : s ^^^ (0 : Word) = s := by simp [Word]

private theorem ordered_shift (s t : Word) (xs : List Word) :
    ordered (s ^^^ t) xs = blocks xs.length s ^^^ ordered t xs := by
  induction xs generalizing s t with
  | nil => simp [ordered, blocks, advance]
  | cons x xs ih =>
    change ordered (blocks 1 (s ^^^ t) ^^^ x) xs = blocks (xs.length + 1) s ^^^ ordered (blocks 1 t ^^^ x) xs
    rw [show blocks 1 (s ^^^ t) ^^^ x = blocks 1 s ^^^ (blocks 1 t ^^^ x) by
      rw [blocks, advance_xor]; ac_rfl, ih]
    congr 1
    unfold blocks
    rw [← advance_add]
    congr 1
    omega

/-- Pair low and high lanes, advancing each low residue by the lane spacing
before XORing it with the corresponding high residue or newly loaded block. -/
def joinLanes (width : Nat) (low high : List Word) : List Word :=
  List.zipWith (fun a b => blocks width a ^^^ b) low high

private theorem ordered_zip (width : Nat) (low high : List Word)
    (h : low.length = high.length) (a b : Word) :
    ordered (blocks width a ^^^ b) (joinLanes width low high) =
      blocks width (ordered a low) ^^^ ordered b high := by
  induction low generalizing high a b with
  | nil => cases high <;> simp_all [joinLanes, ordered]
  | cons x xs ih =>
    cases high with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      change ordered (blocks 1 (blocks width a ^^^ b) ^^^ (blocks width x ^^^ y))
        (joinLanes width xs ys) = blocks width (ordered (blocks 1 a ^^^ x) xs) ^^^ ordered (blocks 1 b ^^^ y) ys
      rw [← ih ys h]
      congr 1
      simp only [blocks, advance_xor]
      rw [show advance (128 * 1) (advance (128 * width) a) = advance (128 * width) (advance (128 * 1) a) from blocks_commute width a]
      ac_rfl

/-- A stride stage on two equal-length groups is equivalent, for every input,
to processing the groups consecutively. This covers repeated 16- and 8-lane
steps and the 8-, 4-, 2-, and 1-lane merges including residual groups. -/
theorem joinLanes_correct (width : Nat) (low high : List Word)
    (hl : low.length = width) (hh : high.length = width) :
    ordered 0 (joinLanes width low high) = ordered 0 (low ++ high) := by
  have h := ordered_zip width low high (hl.trans hh.symm) 0 0
  have zero : blocks width 0 = 0 := advance_zero _
  rw [zero] at h
  change ordered 0 (joinLanes width low high) = _ at h
  rw [h]
  simp only [ordered, List.foldl_append]
  have shift := ordered_shift (ordered 0 low) 0 high
  rw [word_xor_zero, hh] at shift
  exact shift.symm

/-- A horizontal merge pairs the first half of the current group with its second half. -/
def halve (width : Nat) (xs : List Word) : List Word :=
  joinLanes width (xs.take width) (xs.drop width)

private theorem halve_correct (width : Nat) (xs : List Word) (h : xs.length = width + width) :
    (halve width xs).length = width ∧ ordered 0 (halve width xs) = ordered 0 xs := by
  have hl : (xs.take width).length = width := by rw [List.length_take]; omega
  have hr : (xs.drop width).length = width := by rw [List.length_drop]; omega
  constructor
  · simp [halve, joinLanes, List.length_zipWith, hl, hr]
  · simpa only [halve, List.take_append_drop] using
      joinLanes_correct width (xs.take width) (xs.drop width) hl hr

/-- The exact arm64 horizontal merge tree preserves the ordered CRC residue
of any sixteen lanes after any number of stride steps. -/
theorem arm64_hierarchy (xs : List Word) (h : xs.length = 16) :
    ordered 0 (halve 1 (halve 2 (halve 4 (halve 8 xs)))) = ordered 0 xs := by
  obtain ⟨h8, eq8⟩ := halve_correct 8 xs h
  obtain ⟨h4, eq4⟩ := halve_correct 4 _ h8
  obtain ⟨h2, eq2⟩ := halve_correct 2 _ h4
  obtain ⟨_, eq1⟩ := halve_correct 1 _ h2
  exact eq1.trans (eq2.trans (eq4.trans eq8))

private def direct : List Word → Word
  | [] => 0
  | x :: xs => blocks xs.length x ^^^ direct xs

private theorem direct_correct (xs : List Word) : direct xs = ordered 0 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have shift := ordered_shift x 0 xs
    simp [Word] at shift
    change blocks xs.length x ^^^ direct xs = ordered (blocks 1 0 ^^^ x) xs
    rw [show blocks 1 0 = 0 from advance_zero _, zero_word_xor, ih]
    exact shift.symm

/-- The x86 seven-coefficient merge visits the high-distance lanes in descending
stride order, starting its XOR accumulator at the last lane. -/
theorem x86_merge (a b c d e f g h : Word) :
    h ^^^ blocks 7 a ^^^ blocks 6 b ^^^ blocks 5 c ^^^ blocks 4 d ^^^
      blocks 3 e ^^^ blocks 2 f ^^^ blocks 1 g = ordered 0 [a,b,c,d,e,f,g,h] := by
  rw [← direct_correct]
  change _ = blocks 7 a ^^^ (blocks 6 b ^^^ (blocks 5 c ^^^ (blocks 4 d ^^^
    (blocks 3 e ^^^ (blocks 2 f ^^^ (blocks 1 g ^^^ (h ^^^ 0)))))))
  rw [word_xor_zero]
  ac_rfl

/-- Constants loaded into the low and high PMULL/PCLMUL operands. The x86
final merge uses distances seven down to one. The arm64 tree uses distances
sixteen, eight, four, two and one. -/
def hardwarePairs : List (Nat × Word × Word) := [
  (1, 0xe05dd497ca393ae4, 0xdabe95afc7875f40),
  (2, 0x60095b008a9efa44, 0x3be653a30fe1af51),
  (3, 0xb5ea1af9c013aca4, 0x69a35d91c3730254),
  (4, 0x6ae3efbb9dd441f3, 0x081f6054a7842df4),
  (5, 0x2e30203212cac325, 0x0e31d519421a63a5),
  (6, 0x2fe3fd2920ce82ec, 0xe4ce2cd55fea0037),
  (7, 0x9e735cb59b4724da, 0x947874de595052cb),
  (8, 0x8757d71d4fcc1000, 0xd7d86b2af73de740),
  (16, 0x8260adf2381ad81c, 0xf31fd9271e228b79)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Derive each pair from the reflected wire recurrence. The high 64-bit
operand starts one word later in the input stream. -/
theorem hardware_coefficients :
    hardwarePairs.all (fun (n, lo, hi) =>
      (lo == advance (128*n) 1) && (hi == advance (128*n - 64) 1)) = true := by
  decide +kernel

end Makoto.Crc64
