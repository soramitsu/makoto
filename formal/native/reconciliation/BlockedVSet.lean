import Std

/-! Q-register effects for five words of the grouped reconciliation batch.
This is a transcription of Sail Arm v9.4-a instrs64.sail cases 88, 763
and 844, assuming AdvSIMD is enabled. Either branch of v8_base.sail
V_set writes at least 128 bits. Only the low 128 bits are observed here. -/
namespace NiuePay.BlockedVSet
set_option autoImplicit false

abbrev W := BitVec 32
abbrev Q := BitVec 128
abbrev D := BitVec 64
abbrev B := BitVec 8
abbrev H := BitVec 16

inductive Op where
  | bsl (d n m : Nat)
  | uaddlv (d n : Nat)
  | umaxv (d n width : Nat)
  deriving DecidableEq

/-- Only these arrangements are admitted. Fix Q for BSL and UADDLV,
and fix U, size and op on the byte reductions. -/
def decode (w : W) : Option Op :=
  let d := (w.extractLsb' 0 5).toNat
  let n := (w.extractLsb' 5 5).toNat
  let m := (w.extractLsb' 16 5).toNat
  if w &&& 0xffe0fc00#32 = 0x2e601c00#32 then some (.bsl d n m)
  else if w &&& 0xfffffc00#32 = 0x2e303800#32 then some (.uaddlv d n)
  else if w &&& 0xbffffc00#32 = 0x2e30a800#32 then
    some (.umaxv d n (if w.getLsbD 30 then 128 else 64))
  else none

def pins : List (Nat × W) :=
  [(258,0x2e611c59), (260,0x2e631c93), (271,0x2e30a8c6),
   (273,0x6e30ab06), (278,0x2e3038a5)]

theorem decoded : pins.map (fun p => (p.1, decode p.2)) =
    [(258,some (.bsl 25 2 1)), (260,some (.bsl 19 4 3)),
     (271,some (.umaxv 6 6 64)), (273,some (.umaxv 6 24 128)),
     (278,some (.uaddlv 5 5))] := by decide

def vSet {w : Nat} (vl : Nat) (x : BitVec w) : Q := (x.setWidth vl).setWidth 128

theorem qWrite {w vl : Nat} (h : 128 ≤ vl) (x : BitVec w) :
    vSet vl x = x.setWidth 128 := BitVec.setWidth_setWidth_of_le x h

theorem clearUpper {w vl : Nat} (h : 128 ≤ vl) (x : BitVec w) (i : Nat) (hi : w ≤ i) :
    (vSet vl x).getLsbD i = false := by
  rw [qWrite h, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge x i hi, Bool.and_false]

def select (d n m : D) := (d &&& n) ||| ((~~~d) &&& m)

theorem bsl {vl : Nat} (h : 128 ≤ vl) (d n m : D) :
    vSet vl (m ^^^ ((m ^^^ n) &&& d)) = (select d n m).setWidth 128 := by
  rw [qWrite h]
  congr 1
  ext i hi
  simp only [select, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
             BitVec.getElem_not]
  cases d[i] <;> cases n[i] <;> cases m[i] <;> decide

def bytes {w : Nat} (x : BitVec w) : List B :=
  (List.range (w/8)).map (fun i => x.extractLsb' (8*i) 8)

def total (xs : List B) := (xs.map BitVec.toNat).sum
def widened (xs : List B) := xs.foldl (fun a b => a + b.setWidth 16) 0#16

private theorem widenFold (xs : List B) (a : H) :
    xs.foldl (fun s b => s + b.setWidth 16) a = a + BitVec.ofNat 16 (total xs) := by
  induction xs generalizing a with
  | nil => simp [total]
  | cons x xs ih =>
    have t : total (x::xs) = x.toNat + total xs := by simp [total]
    rw [List.foldl_cons, ih, t, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.add_assoc]

private theorem totalBound (xs : List B) : total xs ≤ xs.length * 255 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have t : total (x::xs) = x.toNat + total xs := by simp [total]
    rw [t, List.length_cons, Nat.succ_mul]
    have := x.isLt
    omega

theorem byteSum {vl : Nat} (h : 128 ≤ vl) (x : D) :
    vSet vl (BitVec.ofNat 16 (total (bytes x))) = (widened (bytes x)).setWidth 128 ∧
    (widened (bytes x)).toNat = total (bytes x) ∧ total (bytes x) ≤ 2040 := by
  have bound := totalBound (bytes x)
  have len : (bytes x).length = 8 := by rw [bytes, List.length_map, List.length_range]
  rw [len] at bound
  rw [qWrite h, widened, widenFold, BitVec.zero_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl,bound⟩

/-- The zero seed is neutral for both unsigned reductions. -/
def greatest (xs : List B) := xs.foldl (fun a b => max a b.toNat) 0
def chosen (xs : List B) := xs.foldl (fun a b => if a < b then b else a) 0#8

private theorem maxFold (xs : List B) (a : B) :
    (xs.foldl (fun u v => if u < v then v else u) a).toNat =
    xs.foldl (fun u v => max u v.toNat) a.toNat := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have step : (if a < x then x else a).toNat = max a.toNat x.toNat := by
      simp only [BitVec.lt_def]
      split <;> omega
    rw [step]

private theorem maxZero (xs : List B) (a : Nat) :
    xs.foldl (fun u v => max u v.toNat) a = 0 ↔ a = 0 ∧ ∀ x ∈ xs, x.toNat = 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.max_eq_zero_iff, List.forall_mem_cons, and_assoc]

theorem bytesZero {w : Nat} (whole : w%8 = 0) (x : BitVec w) :
    (∀ b ∈ bytes x, b.toNat = 0) ↔ x = 0#w := by
  constructor
  · intro h
    ext i hi
    have eq : x.extractLsb' (8*(i/8)) 8 = 0#8 :=
      BitVec.toNat_eq.mpr (h _ (List.mem_map.mpr ⟨i/8,List.mem_range.mpr (by omega),rfl⟩))
    have bit := congrArg (fun b : B => b.getLsbD (i%8)) eq
    simp [show i%8 < 8 by omega,
          show 8*(i/8)+i%8 = i by omega] at bit
    simpa using bit
  · rintro rfl b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem byteMax {vl w : Nat} (h : 128 ≤ vl) (whole : w%8 = 0) (x : BitVec w) :
    vSet vl (BitVec.ofNat 8 (greatest (bytes x))) = (chosen (bytes x)).setWidth 128 ∧
    (chosen (bytes x) = 0#8 ↔ x = 0#w) := by
  have exactMax : (chosen (bytes x)).toNat = greatest (bytes x) := maxFold _ 0#8
  constructor
  · rw [qWrite h, ← exactMax, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [BitVec.toNat_eq, exactMax, BitVec.toNat_zero, greatest, maxZero,
        and_iff_right rfl, bytesZero whole]

abbrev Registers := Nat → Q

/-- A single destination/value pair. All sources use the incoming
register file even where Rd is also an input. -/
def write (vl : Nat) (q : Registers) : Op → Nat × Q
  | .bsl d n m =>
    let y := (q m).setWidth 64
    (d, vSet vl (y ^^^ ((y ^^^ (q n).setWidth 64) &&& (q d).setWidth 64)))
  | .uaddlv d n => (d, vSet vl (BitVec.ofNat 16 (total (bytes ((q n).setWidth 64)))))
  | .umaxv d n w => (d, vSet vl (BitVec.ofNat 8 (greatest (bytes ((q n).setWidth w)))))

def step (vl : Nat) (q : Registers) (w : W) := (decode w).map (write vl q)

theorem word258 {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    step vl q 0x2e611c59 = some (25,
      (select ((q 25).setWidth 64) ((q 2).setWidth 64) ((q 1).setWidth 64)).setWidth 128) := by
  change some (write vl q (.bsl 25 2 1)) = _
  simp only [write, bsl h]

theorem word260 {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    step vl q 0x2e631c93 = some (19,
      (select ((q 19).setWidth 64) ((q 4).setWidth 64) ((q 3).setWidth 64)).setWidth 128) := by
  change some (write vl q (.bsl 19 4 3)) = _
  simp only [write, bsl h]

theorem word271 {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    let x := (q 6).setWidth 64
    step vl q 0x2e30a8c6 = some (6, (chosen (bytes x)).setWidth 128) ∧
    (chosen (bytes x) = 0#8 ↔ x = 0#64) := by
  obtain ⟨eq,zero⟩ := byteMax h (by decide) ((q 6).setWidth 64)
  refine ⟨?_,zero⟩
  change some (write vl q (.umaxv 6 6 64)) = _
  rw [write, eq]

theorem word273 {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    step vl q 0x6e30ab06 = some (6, (chosen (bytes (q 24))).setWidth 128) ∧
    (chosen (bytes (q 24)) = 0#8 ↔ q 24 = 0#128) := by
  obtain ⟨eq,zero⟩ := byteMax h (by decide) (q 24)
  refine ⟨?_,zero⟩
  change some (write vl q (.umaxv 6 24 128)) = _
  rw [write, BitVec.setWidth_eq, eq]

theorem word278 {vl : Nat} (h : 128 ≤ vl) (q : Registers) :
    let xs := bytes ((q 5).setWidth 64)
    step vl q 0x2e3038a5 = some (5, (widened xs).setWidth 128) ∧
    (widened xs).toNat = total xs ∧ total xs ≤ 2040 := by
  obtain ⟨eq,rest⟩ := byteSum h ((q 5).setWidth 64)
  refine ⟨?_,rest⟩
  change some (write vl q (.uaddlv 5 5)) = _
  rw [write, eq]

#print axioms decoded
#print axioms qWrite
#print axioms clearUpper
#print axioms bsl
#print axioms byteSum
#print axioms bytesZero
#print axioms byteMax
#print axioms word258
#print axioms word260
#print axioms word271
#print axioms word273
#print axioms word278
end NiuePay.BlockedVSet
