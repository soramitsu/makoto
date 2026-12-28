import HostActual

/-! Adapt checked host arguments to the parameters of Host.Call.
    Only the eight H4 declarations have an observation tuple. Its byte
    arrays are whole shared inputs or their declared prefixes. The count
    itself remains an argument, as in std/intrinsics.spec.mkt. -/
namespace Makoto.S1.HostLive
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive Input where
  | bytes (bs : Host.Bytes)
  | scalar (z : Int)
  deriving DecidableEq

abbrev Inputs := List Input

/-- Positions used in the host status and write window. A start index
    is needed only for an offset output window. Write and Send have a
    bounded return count but no output buffer. -/
def startIndex : HostOp → Option Nat
  | .Read | .ReadAt | .Recv => some 2
  | _ => none

def countIndex : HostOp → Option Nat
  | .Read | .ReadAt | .Recv | .Write | .Send => some 3
  | .Random => some 1
  | .ChachaSeal | .ChachaOpen => some 5
  | _ => none

/-- These projections are total. The slot theorems below exclude the
    fallback values on lists that match the checked parameter table. -/
def scalarAt (xs : List Actual) (t : IntTy) (i : Nat) : Int :=
  match xs[i]? with
  | some (.scalar u z) => if u = t then z else 0
  | _ => 0

def sharedAt (xs : List Actual) (i : Nat) : Host.Bytes :=
  match xs[i]? with
  | some (.shared bs) => bs
  | _ => []

def wordAt (xs : List Actual) (i : Nat) : Nat := (scalarAt xs .Usize i).toNat

def start (op : HostOp) (xs : List Actual) : Nat :=
  (startIndex op).elim 0 (wordAt xs)

def count (op : HostOp) (xs : List Actual) : Nat :=
  (countIndex op).elim 0 (wordAt xs)

inductive Source where
  | whole (i : Nat)
  | prefixOf (i : Nat)
  | value (i : Nat) (ty : IntTy)
  deriving DecidableEq

def sources : HostOp → List Source
  | .X25519Public | .MlKem768Public => [.whole 0]
  | .X25519Shared | .MlKem768Decap => [.whole 0,.whole 1]
  | .BlsSign => [.whole 0,.prefixOf 1,.value 2 .Usize,.whole 3,.whole 4]
  | .Argon2id => [.prefixOf 0,.value 1 .Usize,.whole 2,.value 3 .U32,.value 4 .U32,.value 5 .U32]
  | .ChachaSeal | .ChachaOpen =>
    [.whole 0,.whole 1,.prefixOf 2,.value 3 .Usize,.prefixOf 4,.value 5 .Usize]
  | _ => []

def Source.read (xs : List Actual) : Source → Input
  | .whole i => .bytes (sharedAt xs i)
  | .prefixOf i => .bytes ((sharedAt xs i).take (wordAt xs (i+1)))
  | .value i ty => .scalar (scalarAt xs ty i)

def inputs (op : HostOp) (xs : List Actual) : Inputs :=
  (sources op).map (Source.read xs)

def request (op : HostOp) (xs : List Actual) : Host.Call Inputs :=
  HostDispatch.call op (start op xs) (count op xs) (inputs op xs)

variable {op : HostOp} {xs ys : List Actual} {i : Nat} {ty : IntTy}

theorem offsetCall (h : op = .Read ∨ op = .ReadAt ∨ op = .Recv) (xs : List Actual) :
    (request op xs).start = wordAt xs 2 ∧ (request op xs).n = wordAt xs 3 := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem sendCall (h : op = .Send ∨ op = .Write) (xs : List Actual) :
    (request op xs).n = wordAt xs 3 := by
  rcases h with rfl | rfl <;> rfl

theorem randomCall (xs : List Actual) :
    (request .Random xs).n = wordAt xs 1 := rfl

theorem countedCall (h : op = .ChachaSeal ∨ op = .ChachaOpen) (xs : List Actual) :
    (request op xs).n = wordAt xs 5 := by
  rcases h with rfl | rfl <;> rfl

end Makoto.S1.HostLive
