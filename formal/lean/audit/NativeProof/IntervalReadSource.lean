-- Generated from literal in np_ranges.mkt.
import audit.NativeProof.IntervalArithmetic
namespace NativeProof.IntervalRead
open IntervalArithmetic

def clip (n : Nat) (i : Int) := (min (n : Int) (max 0 i)).toNat
def first (n : Nat) (idx : Interval) := clip n (idx.lo.getD 0)
def last (n : Nat) (idx : Interval) := clip n ((idx.hi.bind fun v => checked (v + 1)).getD n)
def mayMiss (n : Nat) (idx : Interval) :=
  (idx.lo.all fun v => decide (v < 0)) ||
  (idx.hi.all fun v => decide (v ≥ (n : Int)))

def seed (n : Nat) (idx : Interval) : Option Interval :=
  if mayMiss n idx then some (exact 0) else none

end NativeProof.IntervalRead
