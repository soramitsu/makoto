import LinkedClosure

/-!
The 37 instructions from the successful guard to the adapter BL.
Specialize DescriptorMemory's setup interpreter to the current byte
image and prove every individual byte in each descriptor. In particular,
the eighth pointer is loaded from the word at the new SP.
-/
namespace NiuePay.A64.Residual.Adapter
open NiuePay.Batch Bytes
open CallerInput.A64.DescriptorMemory (adapterWords)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def offset (p : Word) (i : Nat) := p + BitVec.ofNat 64 i

def read64 (m : Memory) (p : Word) := little (fun i => m (offset p i))

def write64 (m : Memory) (dst v : Word) : Memory := fun p =>
  if dst.toNat ≤ p.toNat ∧ p.toNat < dst.toNat + 8 then
    some (lane v (p.toNat - dst.toNat))
  else m p

def adjustedBase (base index : Word) (c : Nat) :=
  if 0 < c && c < 7 then base + (index <<< 3) else base + index

structure Setup where
  mem : Memory
  sp : Word
  fp : Word
  totals : Word
  x1 : Word
  x2 : Word
  x3 : Word
  x4 : Word
  x5 : Word
  x6 : Word
  x7 : Word
  kept : Nat → Word

abbrev Regs := Nat → Word

def nonvolatile (x : Regs) : Regs
  | 18 => x 18 | 19 => x 19 | 20 => x 20 | 21 => x 21
  | 22 => x 22 | 23 => x 23 | 24 => x 24 | 25 => x 25
  | 26 => x 26 | 27 => x 27 | 28 => x 28 | _ => 0

private def put (x : Regs) (k : Nat) (v : Word) : Regs :=
  fun r => if r == k then v else x r

private def back (p : Word) (i : Nat) := p - BitVec.ofNat 64 i

private def pair (m : Memory) (p x y : Word) : Memory :=
  write64 (write64 m p x) (offset p 8) y

/-- The retained block uses only 64-bit operations. Register 31 is SP in
address and immediate operations. Instructions which would require an
XZR operand instead are excluded here. STP uses signed scaled offsets. -/
def execute : List Nat → Regs → Memory → Option Setup
  | [], x, m => some ⟨m, x 31, x 29, x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, nonvolatile x⟩
  | w :: tail, x, m =>
    let d := w % 32
    let a := w / 32 % 32
    let imm := w / 1024 % 4096
    let next := fun y => execute tail y m
    if w / 0x400000 == 0x91000000 / 0x400000 then next (put x d (offset (x a) imm))
    else if w / 0x400000 == 0xd1000000 / 0x400000 then next (put x d (back (x a) imm))
    else if w / 0x400000 == 0xf9400000 / 0x400000 && d != 31 then do
      let v ← read64 m (offset (x a) (imm * 8))
      next (put x d v)
    else if w / 0x400000 == 0xf9000000 / 0x400000 && d != 31 then
      execute tail x (write64 m (offset (x a) (imm * 8)) (x d))
    else if w / 0x400000 == 0xa9000000 / 0x400000 && d != 31 && w / 1024 % 32 != 31 then
      let off := w / 32768 % 128
      let p := if off < 64 then offset (x a) (8 * off) else back (x a) (8 * (128 - off))
      execute tail x (pair m p (x d) (x (w / 1024 % 32)))
    else if w == 0xd37df04c then next (put x 12 (x 2 <<< 3))
    else
      let b := w / 65536 % 32
      if w == 0x8b000000 + 65536 * b + 32 * a + d && d != 31 && a != 31 && b != 31 then
        next (put x d (x a + x b))
      else none

def stack (x : Regs) := back (x 31) 160

def saved (x : Regs) (m : Memory) :=
  pair m (offset (stack x) 144) (x 29) (x 30)

private def stores (x : Regs) (m : Memory) (b : Bases) : Setup :=
  let sp := stack x
  let fp := offset sp 144
  let data := fun c => adjustedBase (b c) (x 2) c
  let m := pair m (offset sp 16) (data 0) (x 9)
  let m := pair m (offset sp 32) (data 1) (x 9)
  let m := pair m (offset sp 48) (data 2) (x 9)
  let m := pair m (offset sp 64) (data 3) (x 9)
  let m := pair m (back fp 64) (data 4) (x 9)
  let m := pair m (back fp 48) (data 5) (x 9)
  let m := pair m (back fp 32) (data 6) (x 9)
  let m := pair m (back fp 16) (data 7) (x 9)
  let m := write64 m (offset sp 0) (back fp 16)
  ⟨m, sp, fp, x 0, offset sp 16, offset sp 32, offset sp 48, offset sp 64,
    back fp 64, back fp 48, back fp 32, nonvolatile x⟩

/-- The final data loads use x17 for flags before x8 is overwritten.
Reading them in the other order would lose the vector base. -/
private def lifted (x : Regs) (m : Memory) : Option Setup := do
  let mem := saved x m
  let b0 ← read64 mem (offset (x 8) 8)
  let b1 ← read64 mem (offset (x 8) 32)
  let b2 ← read64 mem (offset (x 8) 56)
  let b3 ← read64 mem (offset (x 8) 80)
  let b4 ← read64 mem (offset (x 8) 104)
  let b5 ← read64 mem (offset (x 8) 128)
  let b7 ← read64 mem (offset (x 8) 176)
  let b6 ← read64 mem (offset (x 8) 152)
  return stores x mem (fun c => match c with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7)

private theorem reduction (x : Regs) (m : Memory) :
    execute adapterWords x m = lifted x m := by rfl

structure Frame (x : Regs) : Prop where
  room : 160 ≤ (x 31).toNat
  aligned : (x 31).toNat % 16 = 0

structure Columns (x : Regs) (m : Memory) (b : Bases) : Prop where
  fit : (x 8).toNat + 192 ≤ 2^64
  aligned : (x 8).toNat % 8 = 0
  separate : (x 8).toNat + 192 ≤ (stack x).toNat ∨ (x 31).toNat ≤ (x 8).toNat
  data : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset (x 8) (24*c + 8 + i)) = some (lane (b c) i)

def outside (x : Regs) (q : Word) :=
  q.toNat < (stack x).toNat ∨ (x 31).toNat ≤ q.toNat

variable {x : Regs} {m : Memory} {b : Bases} {c i k : Nat}

theorem Frame.fit (f : Frame x) : ((stack x).toNat + 160) = (x 31).toNat := by
  have bound := f.room
  have ge : (160 : Word) ≤ x 31 := BitVec.le_def.mpr bound
  change ((x 31) - 160).toNat + 160 = _
  rw [BitVec.toNat_sub_of_le ge]
  exact Nat.sub_add_cancel bound

theorem Frame.position (f : Frame x) (lt : k < 160) :
    (offset (stack x) k).toNat = (stack x).toNat + k := by
  have cap : (stack x).toNat + 160 < 2^64 := by
    change ((stack x).toNat + 160) < 2^64
    rw [f.fit]
    exact (x 31).isLt
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]

private theorem next (p : Word) (a b : Nat) :
    offset (offset p a) b = offset p (a + b) := by
  simp [offset, BitVec.add_assoc, BitVec.ofNat_add]

private theorem previous (p : Word) {a b : Nat} (h : b ≤ a) :
    back (offset p a) b = offset p (a - b) := by
  conv => lhs; rw [← Nat.sub_add_cancel h, ← next]
  simp [offset, back, BitVec.add_sub_cancel]

private theorem savedOutside (f : Frame x) {q : Word} (away : outside x q) :
    saved x m q = m q := by
  have bound := f.fit
  unfold outside at away
  unfold saved pair write64
  rw [next, f.position (by decide : 144 + 8 < 160), f.position (by decide : 144 < 160)]
  split
  · omega
  split
  · omega
  rfl

private theorem dataRead (f : Frame x) (v : Columns x m b) (c : Nat) (hc : c < 8) :
    read64 (saved x m) (offset (x 8) (24*c + 8)) = some (b c) := by
  apply littleEndian
  intro i lt
  rw [next]
  have fit : (x 8).toNat + 192 ≤ 2^64 := v.fit
  have exactPos : (offset (x 8) (24*c + 8 + i)).toNat = (x 8).toNat + (24*c + 8 + i) := by
    rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24*c + 8 + i < 2^64), Nat.mod_eq_of_lt (by omega)]
  have away : outside x (offset (x 8) (24*c + 8 + i)) := by
    have sep := v.separate
    unfold outside
    omega
  rw [savedOutside f away, v.data c hc i lt]

def slot (c : Nat) := 16 * (c+1)
def ptr (x : Regs) (c : Nat) := offset (stack x) (slot c)
def adjusted (x : Regs) (b : Bases) (c : Nat) := adjustedBase (b c) (x 2) c

private def positions : List Nat :=
  [16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,0]

private def payload (x : Regs) (b : Bases) (k : Nat) : Word :=
  if k == 0 then ptr x 7 else if k % 16 == 0 then adjusted x b (k/16 - 1) else x 9

private def copy (x : Regs) (m : Memory) (b : Bases) (keys : List Nat) :=
  keys.foldl (fun mem k => write64 mem (offset (stack x) k) (payload x b k)) m

def delivered (x : Regs) (m : Memory) (b : Bases) : Setup :=
  ⟨copy x (saved x m) b positions, stack x, offset (stack x) 144, x 0,
    ptr x 0, ptr x 1, ptr x 2, ptr x 3, ptr x 4, ptr x 5, ptr x 6, nonvolatile x⟩

private theorem normalized (x : Regs) (m : Memory) (b : Bases) :
    stores x (saved x m) b = delivered x m b := by
  simp only [stores, pair, previous (a := 144) (b := 64) _ (by decide),
             previous (a := 144) (b := 48) _ (by decide),
             previous (a := 144) (b := 32) _ (by decide),
             previous (a := 144) (b := 16) _ (by decide), next]
  rfl

/-- Interpret the 37 words, including the ordered saves, all eight vector
base loads, eight paired stores, the stacked argument and x1 through x7. -/
theorem prepare (f : Frame x) (v : Columns x m b) :
    execute adapterWords x m = some (delivered x m b) := by
  rw [reduction]
  unfold lifted
  dsimp only
  have data := dataRead f v
  rw [show read64 (saved x m) (offset (x 8) 8) = some (b 0) from data 0 (by decide),
      show read64 (saved x m) (offset (x 8) 32) = some (b 1) from data 1 (by decide),
      show read64 (saved x m) (offset (x 8) 56) = some (b 2) from data 2 (by decide),
      show read64 (saved x m) (offset (x 8) 80) = some (b 3) from data 3 (by decide),
      show read64 (saved x m) (offset (x 8) 104) = some (b 4) from data 4 (by decide),
      show read64 (saved x m) (offset (x 8) 128) = some (b 5) from data 5 (by decide),
      show read64 (saved x m) (offset (x 8) 176) = some (b 7) from data 7 (by decide),
      show read64 (saved x m) (offset (x 8) 152) = some (b 6) from data 6 (by decide),
      ← normalized]
  rfl

private theorem inside {k : Nat} (hk : k ∈ positions) : k < 144 ∧ k % 8 = 0 := by
  simp only [positions, List.mem_cons, List.not_mem_nil, or_false] at hk
  omega

private theorem byteAt (f : Frame x) (hk : k ∈ positions) (small : i < 8)
    (m : Memory) (b : Bases) {keys : List Nat} (subset : ∀ j ∈ keys, j ∈ positions) :
    copy x m b keys (offset (stack x) (k+i)) =
      if k ∈ keys then some (lane (payload x b k) i)
      else m (offset (stack x) (k+i)) := by
  obtain ⟨lim, aligned⟩ := inside hk
  induction keys generalizing m with
  | nil => simp [copy]
  | cons a tail ih =>
    have ha := inside (subset a List.mem_cons_self)
    have rest : ∀ j ∈ tail, j ∈ positions := fun j hj => subset j (List.mem_cons_of_mem _ hj)
    change copy x (write64 m (offset (stack x) a) (payload x b a)) b tail _ = _
    rw [ih _ rest]
    simp only [List.mem_cons]
    by_cases h : k ∈ tail
    · simp [h]
    rw [if_neg h, write64, f.position (by omega : k+i < 160), f.position (by omega : a < 160)]
    by_cases eq : k = a
    · subst a
      rw [if_pos (by omega), if_pos (.inl rfl), ← Nat.add_assoc, Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), if_neg (fun yes => h (yes.resolve_left eq))]

private theorem copyOutside (f : Frame x) {q : Word}
    (away : q.toNat < (stack x).toNat ∨ (stack x).toNat + 144 ≤ q.toNat)
    (m : Memory) (b : Bases) {keys : List Nat} (subset : ∀ j ∈ keys, j ∈ positions) :
    copy x m b keys q = m q := by
  induction keys generalizing m with
  | nil => rfl
  | cons a tail ih =>
    have range := inside (subset a List.mem_cons_self)
    have rest : ∀ j ∈ tail, j ∈ positions := fun j hj => subset j (List.mem_cons_of_mem _ hj)
    change copy x (write64 m (offset (stack x) a) (payload x b a)) b tail q = _
    rw [ih _ rest, write64, f.position (by omega : a < 160), if_neg (by omega)]

theorem outsideFrame (f : Frame x) (q : Word) (away : outside x q) :
    (delivered x m b).mem q = m q :=
  (copyOutside (q := q) f (by have fit := f.fit; unfold outside at away; omega) (saved x m) b (keys := positions) (fun _ h => h)).trans
    (savedOutside f away)

theorem stackWord (f : Frame x) (m : Memory) (b : Bases) :
    Arguments.AtWord (delivered x m b).mem (stack x) 0 (ptr x 7) := by
  intro i small
  have h := byteAt (k := 0) f (by decide) small (saved x m) b
    (keys := positions) (fun _ h => h)
  rw [if_pos (by decide)] at h
  simpa only [Stores.address, Stores.slotAddress, Nat.mul_zero, Nat.zero_add,
    BitVec.add_zero, offset] using h

theorem fields (f : Frame x) (m : Memory) (b : Bases) (hc : c < 8) :
    Arguments.AtWord (delivered x m b).mem (ptr x c) 0 (adjusted x b c) ∧
    Arguments.AtWord (delivered x m b).mem (ptr x c) 1 (x 9) := by
  have all (j : Nat) (hj : j < 2) (i : Nat) (small : i < 8) :
      (delivered x m b).mem (Stores.address (ptr x c) j i) =
        some (lane (payload x b (slot c + 8*j)) i) := by
    have key : slot c + 8*j ∈ positions := by
      simp only [positions, List.mem_cons, List.not_mem_nil, or_false, slot]
      omega
    change (delivered x m b).mem (offset (offset (ptr x c) (8*j)) i) = _
    rw [ptr, next, next, ← Nat.add_assoc]
    exact (byteAt f key small (saved x m) b (keys := positions) (fun _ h => h)).trans (if_pos key)
  have cases8 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨all 0 (by decide), all 1 (by decide)⟩

theorem savedWords (f : Frame x) (m : Memory) (b : Bases) :
    Arguments.AtWord (delivered x m b).mem (stack x) 18 (x 29) ∧
    Arguments.AtWord (delivered x m b).mem (stack x) 19 (x 30) := by
  have untouched (j i : Nat) (hj : j = 18 ∨ j = 19) (hi : i < 8) :
      (delivered x m b).mem (Stores.address (stack x) j i) =
      saved x m (offset (stack x) (8*j + i)) := by
    change (delivered x m b).mem (offset (offset (stack x) (8*j)) i) = _
    rw [next]
    apply copyOutside f _ _ _ (fun _ h => h)
    rw [f.position (by omega : 8*j + i < 160)]
    omega
  constructor
  · intro i hi
    rw [untouched _ _ (.inl rfl) hi, saved, pair, next, write64, write64,
      f.position (by omega : 8*18+i < 160), f.position (by decide : 144 + 8 < 160),
      f.position (by decide : 144 < 160), if_neg (by omega), if_pos (by omega)]
    rw [show (stack x).toNat + (8*18+i) - ((stack x).toNat + 144) = i by omega]
  · intro i hi
    rw [untouched _ _ (.inr rfl) hi, saved, pair, next, write64,
      f.position (by omega : 8*19+i < 160), f.position (by decide : 144 + 8 < 160),
      if_pos (by omega)]
    rw [show (stack x).toNat + (8*19+i) - ((stack x).toNat + (144+8)) = i by omega]

theorem preserved (x : Regs) (m : Memory) (b : Bases) {r : Nat}
    (lo : 18 ≤ r) (hi : r ≤ 28) : (delivered x m b).kept r = x r := by
  have cases11 : r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨
      r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 := by omega
  rcases cases11 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def setupWords := (Mach.adapterWords.drop 34).take 37

theorem measured (f : Frame x) (v : Columns x m b) :
    execute setupWords x m = some (delivered x m b) := by
  have trace : setupWords = adapterWords := by rfl
  rw [trace, prepare f v]

-- The save and setup instructions always write the same addresses at
-- a fixed SP. If the first execution changed a byte, the next setup
-- must overwrite it even when all the payloads and the LR differ.
private theorem overwrites (q : Word) (x y : Regs) (b d : Bases) (sp : stack y = stack x)
    (keys : List Nat) (m u v : Memory) (before : Option Byte)
    (same : m q = before ∨ u q = v q) :
    copy x m b keys q = before ∨ copy y u d keys q = copy y v d keys q := by
  induction keys generalizing m u v with
  | nil => exact same
  | cons k tail ih =>
    apply ih (write64 m (offset (stack x) k) (payload x b k))
      (write64 u (offset (stack y) k) (payload y d k))
      (write64 v (offset (stack y) k) (payload y d k))
    rw [sp]
    unfold write64
    split
    · exact .inr rfl
    · exact same

def Replaced (base q : Word) :=
  ∀ (y : Regs) (d : Bases) (u v : Memory), y 31 = base →
    (delivered y u d).mem q = (delivered y v d).mem q

theorem footprint (x : Regs) (m : Memory) (b : Bases) (q : Word) :
    (delivered x m b).mem q = m q ∨ Replaced (x 31) q := by
  by_cases same : (delivered x m b).mem q = m q
  · exact .inl same
  right
  intro y d u v fit
  have sp : stack y = stack x := by rw [stack, stack, fit]
  apply Or.resolve_left (overwrites q x y b d sp positions (saved x m) (saved y u)
    (saved y v) (m q) ?_) same
  unfold saved pair write64
  rw [sp]
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  · exact .inl rfl


theorem pointwise (x : Regs) (m n : Memory) (b : Bases) (q : Word) (same : m q = n q) :
    (delivered x m b).mem q = (delivered x n b).mem q := by
  have localCopy (keys : List Nat) (u v : Memory) (eq : u q = v q) :
      copy x u b keys q = copy x v b keys q := by
    induction keys generalizing u v with
    | nil => exact eq
    | cons k tail ih =>
      apply ih (write64 u (offset (stack x) k) (payload x b k))
        (write64 v (offset (stack x) k) (payload x b k))
      simp only [write64, eq]
  apply localCopy positions (saved x m) (saved x n)
  simp only [saved, pair, write64, same]

#print axioms pointwise
#print axioms footprint
#print axioms measured
#print axioms stackWord
#print axioms fields
#print axioms outsideFrame
#print axioms savedWords
#print axioms preserved
end NiuePay.A64.Residual.Adapter
