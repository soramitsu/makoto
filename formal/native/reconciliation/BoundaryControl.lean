import ProjectionRead

/-!
Scalar live values at the cut points in bounded::<true>. Registers
holding addresses and the generator state are outside this model.
The caller stores the end offset at SP+24 before borrowing x25 for
the countdown. Only the low byte of the return status is defined.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Boundary
open NiuePay.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def reg (n : Nat) : Word := BitVec.ofNat 64 n

structure Control where
  reserve : Nat
  limit : Nat
  decrement : Nat
  deriving DecidableEq

def fixed : Control := ⟨65535,65535,1⟩

def selectLo (a b : Word) : Word := if a.toNat < b.toNat then a else b

def request (c : Control) (x1 : Word) := selectLo x1 (reg c.reserve)

def count (c : Control) (x25 x23 : Word) :=
  let x8 := x25 - x23
  selectLo x8 (reg c.limit)

def high (c : Control) (x25 x23 : Word) := count c x25 x23 + x23

/-- BL push_row followed by SUBS, B.NE. Record producer indices
in the order in which the generator is evaluated. -/
def pushes (c : Control) : Nat → Nat → Word → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, i, x25 => do
    let next := x25 - reg c.decrement
    if next.toNat = 0 then return [i]
    let more ← pushes c fuel (i+1) next
    return i :: more

inductive Route where
  | again (lo : Nat)
  | finish (accepted code : Nat)
  | inconsistent
  deriving DecidableEq

/-- x28 holds the span until the successful reload of the end
offset. The status and local count are separate return registers. -/
def route (x25 x23 x28 saved x0 x1 : Word) : Route :=
  let status := x1.toNat % 256
  if status = 0 then
    if x0.toNat ≠ x28.toNat then .inconsistent
    else if saved.toNat < x25.toNat then .again saved.toNat
    else .finish saved.toNat 0
  else if x0.toNat ≥ x28.toNat then .inconsistent
  else .finish (x0 + x23).toNat status

theorem fits {n : Nat} (h : n < 2^64) : (reg n).toNat = n := by
  rw [reg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem select (a b : Word) :
    (selectLo a b).toNat = min a.toNat b.toNat := by
  unfold selectLo
  split <;> omega

theorem span {len lo : Nat} (size : len < 2^64) (active : lo < len) :
    let n := min 65535 (len-lo)
    (request fixed (reg len)).toNat = min 65535 len ∧
    (count fixed (reg len) (reg lo)).toNat = n ∧
    (high fixed (reg len) (reg lo)).toNat = upperIndex 65535 len lo ∧
    lo < upperIndex 65535 len lo ∧ upperIndex 65535 len lo ≤ len ∧
    0 < n ∧ n ≤ min 65535 len := by
  have diff : (reg len - reg lo).toNat = len - lo := by
    rw [BitVec.toNat_sub, fits size, fits (by omega)]
    omega
  have limit : (reg 65535).toNat = 65535 := by decide
  have n : (count fixed (reg len) (reg lo)).toNat = min 65535 (len-lo) := by
    rw [count,select,diff,show fixed.limit = 65535 from rfl,limit,Nat.min_comm]
  rw [request,select,show fixed.reserve = 65535 from rfl,limit,fits size,high,
    BitVec.toNat_add,n,fits (by omega),upperIndex]
  dsimp only
  omega

theorem countdown {n : Nat} (i : Nat) (pos : 0 < n) (small : n < 2^64)
    (x : Word) (value : x.toNat = n) :
    pushes fixed n i x = some (List.range' i n) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    have less : (x - reg fixed.decrement).toNat = n := by
      rw [BitVec.toNat_sub, value,show (reg fixed.decrement).toNat = 1 by decide]
      omega
    rw [pushes,less,List.range'_succ]
    by_cases last : n = 0
    · rw [last]
      rfl
    · rw [if_neg last, ih (i+1) (by omega) (by omega) _ less]
      rfl

/-- The guard rejects both forged success counts and refusals
claiming a full slice. Unspecified status bits are immaterial. -/
theorem guards (len lo n saved a status : Word) :
    route len lo n saved a status = .inconsistent ↔
      (if status.toNat % 256 = 0 then a.toNat ≠ n.toNat else n.toNat ≤ a.toNat) := by
  unfold route
  by_cases ok : status.toNat % 256 = 0
  · simp only [if_pos ok]
    split
    · simp_all
    · split <;> simp_all
  · simp only [if_neg ok]
    split <;> simp_all

theorem returned {len lo hi : Nat} {o : Outcome Totals}
    (size : len < 2^64) (safe : safeCall 65535 len lo hi o)
    (n saved status : Word) (spanEq : n.toNat = hi-lo) (endEq : saved.toNat = hi)
    (byte : status.toNat % 256 = o.code) :
    route (reg len) (reg lo) n saved o.accepted status =
      (if o.code = 0 then
        if hi < len then .again hi else .finish hi 0
       else .finish (lo + o.accepted.toNat) o.code) := by
  obtain ⟨_,_,_,fitsLo,_,sum,_,used⟩ := safe
  rw [route,byte,spanEq,endEq,fits size]
  by_cases ok : o.code = 0
  · rw [if_pos ok] at used
    simp only [if_pos ok,used,ne_eq,not_true_eq_false,if_false]
  · rw [if_neg ok] at used
    rw [if_neg ok,if_neg ok,if_neg (by omega),BitVec.toNat_add,fits fitsLo,
      Nat.mod_eq_of_lt (by omega),Nat.add_comm]

#print axioms span
#print axioms countdown
#print axioms guards
#print axioms returned
end NiuePay.A64.Deferred.Capture.Projection.Boundary
