import HistoryTable

/-!
Each helper has one borrowed chain and one owned entry. A call moves
the entry to a separate frame. A normal return requires every owned
local to have been consumed. A rejected reservation must also record
which entry was dropped. A frame fault has no normal return.
-/
namespace NativeProof.AppendCore
open GetAllocation (Bytes)
open SearchRead (Chain)
open HistoryTable (Space space space_sound)

abbrev Entry := Bytes × Bytes

inductive Trace where
  | fault
  | done (ok : Bool)
  | reserve (n : Nat) (resume : Bool → Trace)
  | push (e : Entry) (next : Trace)
  | drop (e : Entry) (next : Trace)

inductive Value where
  | entry (e : Entry)
  | flag (b : Bool)
  | unit
  | error
  | reply (tag : Nat)

def copyable : Value → Bool
  | .entry _ => false
  | _ => true

inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)
  | flag (b : Bool)
  | unit

abbrev Slots := List (Nat × Value)
abbrev Return := Value → Trace
abbrev Next := Slots → Trace
abbrev Step := Return → Next → Next

def read (s : Slots) : Operand → Option (Value × Slots)
  | .move i => do
    let x ← s.lookup i
    return (x, s.filter (fun slot => slot.1 != i))
  | .copy i => do
    let x ← s.lookup i
    if copyable x then return (x, s) else failure
  | .flag b => some (.flag b, s)
  | .unit => some (.unit, s)

def put (s : Slots) (i : Nat) (x : Value) (next : Next) : Trace :=
  if i == 0 || (s.lookup i).isSome then .fault else next ((i, x) :: s)

def block : List Step → Step
  | [], _, next => next
  | op :: rest, ret, next => op ret (block rest ret next)

def enter (ops : List Step) (e : Entry) (ret : Return) :=
  block ops ret (fun _ => .fault) [(1, .entry e)]

def assign (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (x, s) => put s i x next
  | _ => .fault

def reserve (i n : Nat) : Step := fun _ next s =>
  .reserve n (fun ok => put s i (.flag ok) next)

def negate (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.flag b, s) => put s i (.flag (!b)) next
  | _ => .fault

def branch (arg : Operand) (yes no : List Step) : Step := fun ret next s =>
  match read s arg with
  | some (.flag b, s) => block (if b then yes else no) ret next s
  | _ => .fault

def allocError (i : Nat) : Step := fun _ next s => put s i .error next

def variant (i tag : Nat) (arg : Operand) : Step := fun _ next s =>
  match tag, read s arg with
  | 0, some (.unit, s) | 1, some (.error, s) => put s i (.reply tag) next
  | _, _ => .fault

def release (i : Nat) : Step := fun _ next s =>
  match read s (.move i) with
  | some (.entry e, s) => .drop e (next s)
  | _ => .fault

def push (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.entry e, s) => .push e (next s)
  | _ => .fault

def invoke (helper : List Step) (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.entry e, s) => enter helper e fun r =>
    match r with
    | .reply tag => put s i (.reply tag) next
    | _ => .fault
  | _ => .fault

def switchOn (arg : Operand) (arms : List (Nat × List Step)) : Step := fun ret next s =>
  match read s arg with
  | some (.reply tag, s) =>
    match arms.lookup tag with
    | some ops => block ops ret next s
    | _ => .fault
  | _ => .fault

def exit (arg : Operand) : Step := fun ret _ s =>
  match read s arg with
  | some (x, s) => if s.all (fun slot => copyable slot.2) then ret x else .fault
  | _ => .fault

def helper : List Step :=
@helper@

def selected (helper : List Step) : List Step :=
@selected@

def start (ops : List Step) (e : Entry) : Trace :=
  enter ops e fun r => match r with
    | .flag ok => .done ok
    | _ => .fault

theorem entry (e : Entry) (ret : Return) :
    enter helper e ret = .reserve 1 (fun ok =>
      if ok then .push e (ret (.reply 0)) else .drop e (ret (.reply 1))) := by
  apply congrArg (Trace.reserve 1)
  funext ok
  cases ok <;> rfl

theorem control (e : Entry) :
    start (selected helper) e = .reserve 1 (fun ok =>
      if ok then .push e (.done true) else .drop e (.done false)) := by
  apply congrArg (Trace.reserve 1)
  funext ok
  cases ok <;> rfl

-- Capacity counts entries. The native allocator takes a byte count.
def allocate (len cap n : Nat) (deny : Bool) : Space :=
  match WideReserve.nativePlan (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)
      (BitVec.ofNat 64 n) 48 with
  | .fits => ⟨true, cap, []⟩
  | .refuse => ⟨false, cap, []⟩
  | .request count => ⟨!deny, if deny then cap else count, [count * 48]⟩

theorem reserve_one (len cap : Nat) (deny : Bool)
    (room : len ≤ cap) (budget : cap ≤ WideReserve.slots 48) :
    allocate len cap 1 deny = space len cap true deny := by
  have fit : cap < 2^64 := Nat.lt_of_le_of_lt budget (by decide)
  have lenEq : (BitVec.ofNat 64 len).toNat = len :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room fit)
  have capEq : (BitVec.ofNat 64 cap).toNat = cap := Nat.mod_eq_of_lt fit
  have le : BitVec.ofNat 64 len ≤ BitVec.ofNat 64 cap := by
    simpa only [BitVec.le_def, lenEq, capEq] using room
  rw [allocate, WideReserve.agree _ _ _ _ le (by decide), lenEq, capEq]
  rfl

structure Result where
  chain : Chain
  cap : Nat
  calls : List Nat
  ok : Bool
  deriving DecidableEq

abbrev Report := Result × List Entry

def resolve (xs : Chain) (cap : Nat) (deny : Bool) : Trace → Option Report
  | .fault => none
  | .done ok => some (⟨xs, cap, [], ok⟩, [])
  | .reserve n next => do
    let p := allocate xs.length cap n deny
    let (out, freed) ← resolve xs p.cap (deny && p.calls.isEmpty) (next p.ok)
    return ({ out with calls := p.calls ++ out.calls }, freed)
  | .push e next =>
    if xs.length < cap then resolve (xs ++ [e]) cap deny next else none
  | .drop e next => do
    let (out, freed) ← resolve xs cap deny next
    return (out, e :: freed)

def run (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool) : Option Result :=
  (resolve xs cap deny (start (selected helper) e)).map Prod.fst

theorem owned (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool)
    (room : xs.length ≤ cap) (budget : cap ≤ WideReserve.slots 48) :
    resolve xs cap deny (start (selected helper) e) =
      some (let p := space xs.length cap true deny
            (⟨if p.ok then xs ++ [e] else xs, p.cap, p.calls, p.ok⟩, if p.ok then [] else [e])) := by
  have enough := (space_sound xs.length cap true deny room budget).2.2.2
  rw [control, resolve, reserve_one _ _ _ room budget]
  cases ok : (space xs.length cap true deny).ok with
  | false => simp [resolve, ok]
  | true =>
    have spare : xs.length < (space xs.length cap true deny).cap := enough ok
    simp [resolve, ok, spare]

theorem agrees (xs : Chain) (cap : Nat) (e : Entry) (deny : Bool)
    (room : xs.length ≤ cap) (budget : cap ≤ WideReserve.slots 48) :
    run xs cap e deny = some (let p := space xs.length cap true deny
      (⟨if p.ok then xs ++ [e] else xs, p.cap, p.calls, p.ok⟩ : Result)) := by
  rw [run, owned _ _ _ _ room budget]
  rfl

@controls@

private def sample : Entry := ([97], [42])

private def attempt (ops : List Step) (deny : Bool) :=
  resolve [] 0 deny (start ops sample)

-- All requests here concern an empty bucket. Reserving two entries
-- changes both the physical request and capacity, even on success.
theorem changedReservation :
    attempt (selected helper) false = some (⟨[sample], 1, [48], true⟩, []) ∧
    attempt (selected reserveTwo) false = some (⟨[sample], 2, [96], true⟩, []) ∧
    attempt (selected badGuard) true = none := by decide +kernel

theorem changedOwnership :
    attempt (selected lostEntry) true = none ∧
    attempt (selected copiedEntry) false = none ∧
    attempt (selected skippedPush) false = none ∧
    attempt (copiedInput helper) true = none := by decide +kernel

-- A wrapper can preserve every allocator observation and still return
-- a spurious success when the callee has released the entry.
theorem changedReply :
    attempt (selected helper) true = some (⟨[], 0, [48], false⟩, [sample]) ∧
    attempt (hiddenError helper) true = some (⟨[], 0, [48], true⟩, [sample]) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``entry
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``reserve_one
  checkNativeProofAxioms ``owned
  checkNativeProofAxioms ``agrees
  checkNativeProofAxioms ``changedReservation
  checkNativeProofAxioms ``changedOwnership
  checkNativeProofAxioms ``changedReply

end NativeProof.AppendCore
