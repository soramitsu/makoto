/- Generated from np_ranges.mkt. -/
namespace NativeProof.IntervalArithmetic

def corner0 (al _ah bl _bh : Int) := al * bl
def corner1 (al _ah _bl bh : Int) := al * bh
def corner2 (_al ah bl _bh : Int) := ah * bl
def corner3 (_al ah _bl bh : Int) := ah * bh

-- np_ranges folds the four corners in pairs. The nesting does not change the result,
-- because `min` and `max` are associative, and the proofs accept it as it is.
def fourLo (a b c d : Int) := min (min a b) (min c d)
def fourHi (a b c d : Int) := max (max a b) (max c d)

inductive Order | le | lt | ge | gt

def direction : Order → Bool × Bool
  | .le => (false, false)
  | .lt => (false, true)
  | .ge => (true, false)
  | .gt => (true, true)

inductive Arithmetic | add | sub | mul

def transfer : Arithmetic → Arithmetic
  | .add => .add
  | .sub => .sub
  | .mul => .mul
def modLower : Int := 0
def divNumerator : Int := 0
def divDenominator : Int := 1

inductive FactOp | le | lt | ge | gt | equal | unequal deriving DecidableEq

def observation : FactOp → Option (Bool × Int × Bool)
  | .le => some (false, 0, false)
  | .ge => some (true, 0, false)
  | .lt => some (false, 1, false)
  | .gt => some (true, 1, false)
  | .equal => some (false, 0, true)
  | .unequal => none
def bothProved (a b : Bool) := a && b
def eitherProved (a b : Bool) := a || b

inductive Relation | le | lt | ge | gt | eq | ne | iff | imp
def reflexive : Relation → Bool
  | .le | .ge | .eq | .iff | .imp => true
  | _ => false
def compareSingleton (present singleton equality : Bool) := present && singleton && equality
def before (a b : Int) := decide (a < b)
def after (a b : Int) := decide (a < b)
def rounds : Nat := 3
def exhausted : Bool := false

end NativeProof.IntervalArithmetic
