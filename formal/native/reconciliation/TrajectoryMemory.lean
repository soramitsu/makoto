import TrajectoryBatch

/-! A successful direct load equals the byte-by-byte fold in RetailDecode.
The image is indexed by global row, without reference to execution time.
A successful read has to fit entirely in one column or in the stack. -/
namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

abbrev Image := Nat → Window

def octet (v i : Nat) := (v >>> (8*i)) % 256

def col (image : Image) (a lo width : Nat) (get : Window → Nat) :=
  let w := image ((a-lo)/width)
  if lo ≤ a ∧ a < lo+width*1000000 then some (octet (get w) (a-(lo+width*w.first))) else none

def memory (image : Image) (stack : Nat) : Memory := fun a =>
  if base ≤ a then if a < base+4096 then some (octet stack (a-base)) else none
  else if a < 0x20285ee00 then col image a 0x201f0bdc0 1 Window.kind
  else if a < 0x20385ee00 then col image a 0x20285ee00 8 Window.due
  else if a < 0x20485ee00 then col image a 0x20385ee00 8 Window.received
  else if a < 0x20585ee00 then col image a 0x20485ee00 8 Window.waived
  else if a < 0x20685ee00 then col image a 0x20585ee00 8 Window.count
  else if a < 0x20785ee00 then col image a 0x20685ee00 8 Window.assessedCount
  else if a < 0x208f0bdc0 then col image a 0x20785ee00 8 Window.assessedFee
  else col image a 0x208f0bdc0 1 Window.flags

def loads (mem : Memory) (a n : Nat) : Option Nat :=
  (List.range n).foldlM (fun accum i => do
    let byte ← mem (a+i)
    guard (byte < 256)
    return accum + (byte <<< (8*i))) 0

theorem packed (mem : Memory) (a v n : Nat)
    (bytes : ∀ i, i < n → mem (a+i) = some (octet v i)) :
    loads mem a n = some (cut v (8*n)) := by
  have maskEq (k : Nat) : cut v k = v % 2^k := by
    simp only [cut,mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
  induction n with
  | zero => simp [loads,cut,mask]
  | succ n ih =>
    have h := ih fun i lt => bytes i (by omega)
    have lt : octet v n < 256 := Nat.mod_lt _ (by decide)
    simp only [loads] at h ⊢
    rw [List.range_succ,List.foldlM_append,h]
    have sum := Nat.mod_add_div (v % (2^(8*n)*256)) (2^(8*n))
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.mul_comm (2^(8*n))] at sum
    simp only [List.foldlM_cons,List.foldlM_nil,bind,Option.bind,bytes n (by omega),
      guard,lt,if_true,Option.pure_def]
    rw [maskEq,maskEq,show 8*(n+1) = 8*n+8 by omega,Nat.pow_add]
    simp only [octet,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    exact congrArg some sum

structure Covers (image : Image) (w : Window) : Prop where
  bound : w.first+w.rows ≤ 1000000
  present : ∀ i, w.first ≤ i → i < w.first+w.rows → image i = w

def Valid (image : Image) (fetch : Reader) :=
  ∀ stack a n, (fetch stack a n).2 = true →
    a+n ≤ 2^64 ∧ loads (memory image stack) a n = some (fetch stack a n).1

private theorem slice {mem : Memory} {lo size data a n : Nat}
    (ok : (readAt lo size data a n).2 = true) (bound : lo+size ≤ 2^64)
    (hit : ∀ i, i < n → lo ≤ a → a+n ≤ lo+size →
      mem (a+i) = some (octet data (a+i-lo))) :
    a+n ≤ 2^64 ∧ loads mem a n = some (readAt lo size data a n).1 := by
  have h : lo ≤ a ∧ a+n ≤ lo+size := of_decide_eq_true ok
  refine ⟨by omega, packed mem a (data >>> (8*(a-lo))) n ?_⟩
  intro i hi
  rw [hit i hi h.1 h.2]
  simp only [octet,← Nat.shiftRight_add]
  rw [show 8*(a-lo)+8*i = 8*(a+i-lo) by omega]

theorem valid {image : Image} {w : Window} (cover : Covers image w) :
    Valid image (reader w) := by
  have size := cover.bound
  intro stack a n
  simp only [reader,base]
  split
  · intro ok
    apply slice ok (by decide)
    intro i hi lo top
    simp only [memory,base,if_pos (show 0x30ffff000 ≤ a+i by omega),
      if_pos (show a+i < 0x30ffff000+4096 by omega)]
  repeat' first
    | split
    | intro ok
      apply slice ok (by omega)
      intro i hi lo top
      simp only [memory,base]
      repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
      unfold col
      rw [if_pos (by omega)]
      try simp only [Nat.one_mul]
      rw [cover.present] <;> omega

#print axioms packed
#print axioms valid
end NiuePay.Trajectory
