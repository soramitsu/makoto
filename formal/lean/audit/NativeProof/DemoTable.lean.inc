import TableUpdates

/-!
Finite correspondence for the linked store demo. The caller, display arms and
expected observations come from the Core observer. Run that caller on an
initially empty table. Preserve the selected chain's capacity across removal.
The model only needs the public effects of a failed write: the operation
stops at the denied request, before another public operation can run.
-/
namespace NativeProof.DemoTable
open GetAllocation SearchRead SearchExecution TableUpdates

structure State where
  buckets : Buckets := empty
  capacity : Fin 4 → Nat := fun _ => 0
  history : List (Bytes × Option Bytes) := []
  requests : List Nat := []
  output : Bytes := []
  failAt : Nat

inductive Op where
  | put (k data : Bytes)
  | erase (k : Bytes)
  | undo
  | read (k : Bytes) (want : Bool)

structure Payload where
  val : Bytes

inductive Read where
  | hit (data : Payload)
  | miss
  | error

-- On these inputs this is the conclusion of DemoExecution.sameBytesCorrect.
def sameBytes (a b : Bytes) : Option Bool := some (decide (a = b))

def display : Bool → Read → Bool × Bytes
@display@

-- A fresh bulk clone and a byte-at-a-time copy have different costs.
def fresh (xs : Bytes) : Option (List Nat) :=
  let (ok, count) := ReadReserve.cost xs.length (some 0)
  if ok then some (List.replicate count xs.length) else none

def grow (len cap stride : Nat) : Option (Nat × List Nat) := do
  if len > cap then failure
  else
    match WideReserve.interpPlan len cap 1 stride with
    | .fits => return (cap, [])
    | .request next => return (next, [next * stride])
    | .refuse => failure

def pushes : Nat → Option (Nat × List Nat)
  | 0 => some (0, [])
  | i + 1 => do
    let (cap, n) ← pushes i
    let (next, extra) ← grow i cap 1
    return (next, n ++ extra)

def copied (v : Option Bytes) (copy : Bytes → Option (List Nat)) : Option (List Nat) :=
  match v with
  | none => some []
  | some data => copy data

-- Plan one successful operation. All requests are fallible. On failure
-- the demo uses neither the result nor a later mutation of this store.
def commit (s : State) (next : State) (charges : List Nat) (reply : Bool) : Bool × State :=
  let all := s.requests ++ charges
  if s.requests.length < s.failAt ∧ s.failAt ≤ all.length then
    (false, { s with requests := all.take s.failAt })
  else (reply, { next with requests := all })

def edit (s : State) (k : Bytes) (data : Option Bytes) (undo : Bool) : Option (Bool × State) := do
  let previous ← lookup s.buckets k
  let slot := bucket k
  let cap := s.capacity slot
  let (nextCap, growth) ← if previous.isNone && data.isSome then
      grow (s.buckets slot).length cap 48 else some (cap, [])
  let (changed, .ok old) ← write s.buckets k data true | failure
  if old ≠ previous then failure
  let key ← fresh k
  let bytes ← copied data (fun xs => (pushes xs.length).map Prod.snd)
  let saved ← if !undo && data.isSome then copied previous fresh else some []
  let charges := if undo then key ++ bytes ++ growth
      else key ++ key ++ bytes ++ saved ++ [72] ++ growth
  let history := if undo then s.history.tail else (k, old) :: s.history
  let next := { s with
    buckets := changed
    history := history
    capacity := fun i => if i = slot then nextCap else s.capacity i }
  return commit s next charges (undo || data.isSome || old.isSome)

def perform (s : State) : Op → Option (Bool × State)
  | .put k data => edit s k (some data) false
  | .erase k => edit s k none false
  | .undo =>
    match s.history with
    | [] => some (false, s)
    | (k, v) :: _ => edit s k v true
  | .read k want => do
    let previous ← lookup s.buckets k
    let answer := fun i => if s.requests.length + i + 1 = s.failAt then none else some i
    let (result, n) := predicted k previous answer
    let key ← fresh k
    let value ← copied previous fresh
    let charges := (key ++ value).take n
    if charges.length ≠ n then failure
    let reply := match result with
      | .ok (some xs) => Read.hit ⟨xs⟩
      | .ok none => Read.miss
      | .error () => Read.error
    let (ok, text) := display want reply
    return (ok, { s with requests := s.requests ++ charges, output := s.output ++ text })

abbrev Observation := Nat × List Nat × Bytes
abbrev Program := State → Option Observation

def stop (status : Nat) : Program := fun s => some (status, s.requests, s.output)

def step (op : Op) (yes no : Program) : Program := fun s => do
  let (ok, next) ← perform s op
  if ok then yes next else no next

def start (code : Program) (fault : Nat) := code { failAt := fault }

def caller (step : Op → Program → Program → Program) : Nat → Option Observation :=
  @entry@

def run := caller step

-- Each failed execution must issue exactly the corresponding prefix
-- of the successful ARM64 request sizes, including the denied request.
def sizes : List Nat :=
  [6, 6, 1, 2, 4, 72, 48, 6, 6, 1, 2, 4, 8, 3, 72, 6, 5, 6, 6, 72, 6, 6, 1, 2, 4, 8, 6, 5]

theorem count : sizes.length = 28 := by decide
run_cmd checkNativeProofAxioms ``count

@runs@

-- Isolate the two pieces of state on which reinsertion depends.
private def changeErase (change : State → State) (op : Op) (yes no : Program) : Program :=
  match op with
  | .erase _ => step op (fun s => yes (change s)) no
  | _ => step op yes no

-- Releasing the chain at deletion moves failure 27 from the last read
-- to the undo. The failed operation then produces no error line.
theorem lostCapacity :
    caller (changeErase (fun s => { s with capacity := fun _ => 0 })) 27 =
      some (1, sizes.take 26 ++ [48], [103, 114, 101, 101, 110, 10, 45, 10]) := by decide +kernel

private def forget (s : State) : State :=
  match s.history with
  | [] => s
  | (k, _) :: tail => { s with history := (k, none) :: tail }

theorem lostValue :
    caller (changeErase forget) 0 =
      some (1, sizes.take 21 ++ [6, 6], [103, 114, 101, 101, 110, 10, 45, 10, 45, 10]) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``lostCapacity
  checkNativeProofAxioms ``lostValue

end NativeProof.DemoTable
