import audit.NativeProof.MatrixColumn
import audit.NativeProof.MatrixWire

namespace NativeProof.MatrixFold
open Comparison (Digits)
open MatrixWire

structure Bucket where
  pos : Digits
  neg : Digits
  a : Nat
  b : Nat
  wide : Bool

def posTotal (s : Bucket) := Limbs.eval (Addition.normalized s.pos) + s.a
def negTotal (s : Bucket) := Limbs.eval (Addition.normalized s.neg) + s.b

def delta (m : Input) (r c : Nat) (negative : Bool) :=
  if (cell m r c).negative = negative then weight m r * (field m r c 1 + 2^64*field m r c 2) else 0

/-- Conditions established by one accepted row transition. Bound the
in-register fast sums independently of the wide arithmetic. -/
def transition (m : Input) (r c : Nat) (before after : Bucket) :=
  posTotal after = posTotal before + delta m r c false ∧
  negTotal after = negTotal before + delta m r c true

theorem skip_zero (m : Input) (r c : Nat) (s : Bucket) (zero : weight m r = 0) :
    transition m r c s s := by simp [transition,delta,zero]

theorem skip_zero_cell (m : Input) (r c : Nat) (s : Bucket) (lo : field m r c 1=0) (hi : field m r c 2=0) :
    transition m r c s s := by simp [transition,delta,lo,hi]

theorem short_add (m : Input) (r c : Nat) (s : Bucket) (high : field m r c 2=0) :
    transition m r c s
      (if (cell m r c).negative then {s with b := s.b + field m r c 1 * weight m r}
       else {s with a := s.a + field m r c 1 * weight m r}) := by
  cases sign : (cell m r c).negative <;>
    simp [transition,delta,sign,high,posTotal,negTotal,Nat.mul_comm,Nat.add_assoc]

theorem wide_add (m : Input) (r c : Nat) (s : Bucket) (p n : Digits)
    (positive : Limbs.eval (Addition.normalized p) = Limbs.eval (Addition.normalized s.pos) + delta m r c false)
    (negative : Limbs.eval (Addition.normalized n) = Limbs.eval (Addition.normalized s.neg) + delta m r c true) :
    transition m r c s {s with pos:=p, neg:=n, wide:=true} := by
  simp only [transition,posTotal,negTotal,positive,negative]
  omega

-- The row-loop induction applies to any concrete execution for which the
-- corresponding step has been verified. No witness-search hypothesis occurs.
inductive RunRows (m : Input) (c : Nat) : Nat → Nat → Bucket → Bucket → Prop
  | done (r : Nat) (s : Bucket) : RunRows m c r 0 s s
  | step {r n before mid final} : transition m r c before mid →
      RunRows m c (r+1) n mid final → RunRows m c r (n+1) before final

theorem totals (m : Input) (c r n : Nat) (s t : Bucket) (run : RunRows m c r n s t) :
    posTotal t = posTotal s + subtotal false (wire m r n) c ∧
    negTotal t = negTotal s + subtotal true (wire m r n) c := by
  induction run with
  | done r s => simp [wire,subtotal]
  | step h _ ih =>
    simp only [tail_total]
    unfold transition delta at h
    omega

/-- The bounded short sum remains a legal u64 at the next row. -/
theorem short_fits (r n l w : Nat) (hr : r<65536) (acc : n ≤ r * (0xffffffff*0xffff))
    (hl : l≤0xffffffff) (hw : w≤0xffff) :
    l*w<2^64 ∧ n+l*w<2^64 ∧ n+l*w ≤ (r+1)*(0xffffffff*0xffff) := by
  have product := Nat.mul_le_mul hl hw
  simp only [Nat.add_mul,Nat.one_mul]
  omega

def zero : Digits := ⟨0,0,0,0,0,0,0⟩
def empty : Bucket := ⟨zero,zero,0,0,false⟩

theorem check_column (m : Input) (c : Nat) (s : Bucket)
    (rowsOK : RunRows m c 0 (rows m) empty s)
    (valid : MatrixColumn.valid c (posTotal s) (negTotal s)) :
    MatrixColumn.valid c (subtotal false (full m) c) (subtotal true (full m) c) := by
  have ⟨p,n⟩ := totals _ _ _ _ _ _ rowsOK
  have ep : posTotal empty = 0 := by decide
  have en : negTotal empty = 0 := by decide
  simp only [ep,en,Nat.zero_add] at p n
  unfold full
  rwa [← p, ← n]

theorem matrix_sound (m : Input) (xs : List Int) (width : xs.length+1=columns m)
    (accepted : ∀ c, c < columns m → ∃ s, RunRows m c 0 (rows m) empty s ∧ MatrixColumn.valid c (posTotal s) (negTotal s)) :
    ¬ (∀ r ∈ decoded (full m), 0 ≤ value r.2 xs) := by
  apply from_columns _ _ width
  · obtain ⟨s,run,v⟩ := accepted 0 m.colsPositive
    exact check_column _ _ _ run v
  · intro c hc small
    obtain ⟨s,run,v⟩ := accepted c small
    simpa only [MatrixColumn.valid,if_neg (Nat.ne_of_gt hc)] using check_column _ _ _ run v

end NativeProof.MatrixFold
