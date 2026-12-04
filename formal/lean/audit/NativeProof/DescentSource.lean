/- Generated from Ukehi recursive call and guard decisions by recursive_descent.py. -/
namespace NativeProof.Descent

inductive Relation | le | lt | ge | gt | equal | unequal
  deriving Repr, DecidableEq

/-- The second component records whether the checker exchanged the endpoints. -/
def normalize : Relation → Bool → Relation × Bool
  | .equal, false => (.unequal, false)
  | .equal, true => (.equal, false)
  | .ge, false => (.lt, false)
  | .ge, true => (.le, true)
  | .gt, false => (.le, false)
  | .gt, true => (.lt, true)
  | .le, false => (.lt, true)
  | .le, true => (.le, false)
  | .lt, false => (.le, true)
  | .lt, true => (.lt, false)
  | .unequal, false => (.equal, false)
  | .unequal, true => (.unequal, false)

inductive BoundAction | weak | strict | nonzero | skip

def boundAction : Relation → BoundAction
  | .equal => .weak
  | .ge => .skip
  | .gt => .skip
  | .le => .weak
  | .lt => .strict
  | .unequal => .nonzero

def ordersForward : Relation → Bool
  | .equal => true
  | .ge => false
  | .gt => false
  | .le => true
  | .lt => true
  | .unequal => false

def orderReverse : Relation := .equal

def moveLimit : Nat := 128
def minDivisor : Int := 2
def minDividend : Int := 1
def minDecrementBase : Int := 0
def minPrefixLength : Int := 1

def trueScope : Bool := true
def falseScope : Bool := false

end NativeProof.Descent
