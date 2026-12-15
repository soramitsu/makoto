import RestoreClone

/-!
The sole shared input is a byte slice. The projection checks the source
place of every length and extension against the method's parameter type.
Only the constructor owns its local vector. A failed reservation must
drop it before returning Err. A returned String takes ownership on Ok.
-/
namespace NativeProof.CloneCore
open GetAllocation (Bytes)
open ByteReserve (Block native)

inductive Trace where
  | fault
  | done (out : Option Block)
  | reserve (dst : Block) (n : Nat) (resume : Bool → Block → Trace)
  | extend (dst : Block) (src : List UInt8) (resume : Block → Trace)
  | drop (dst : Block) (next : Trace)

inductive Value where
  | flag (b : Bool)
  | size (n : Nat)
  | error
  | vec (b : Block)
  | string (b : Block)
  | result (out : Option Block)

def copyable : Value → Bool
  | .flag _ | .size _ | .error => true
  | _ => false

inductive Operand where
  | copy (i : Nat)
  | move (i : Nat)
  | zero

abbrev Slots := List (Nat × Value)
abbrev Next := Slots → Trace
abbrev Step := List UInt8 → Next → Next

def take (s : Slots) (i : Nat) : Option (Value × Slots) := do
  let x ← s.lookup i
  return (x, s.filter (fun slot => slot.1 != i))

def read (s : Slots) : Operand → Option (Value × Slots)
  | .move i => take s i
  | .copy i => do
    let x ← s.lookup i
    if copyable x then return (x, s) else failure
  | .zero => some (.size 0, s)

-- Local zero is borrowed and can never be rebound. The only mutable
-- slot is the vector. A mutable call consumes it and puts it back.
def put (s : Slots) (i : Nat) (x : Value) (next : Next) : Trace :=
  if i == 0 || (s.lookup i).isSome then .fault else next ((i, x) :: s)

def block : List Step → Step
  | [], _, next => next
  | op :: rest, src, next => op src (block rest src next)

def fresh (i : Nat) : Step := fun _ next s => put s i (.vec ⟨none, 0, []⟩) next
def lengthOf (i : Nat) : Step := fun src next s => put s i (.size src.length) next
def allocError (i : Nat) : Step := fun _ next s => put s i .error next

def assign (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (x, s) => put s i x next
  | _ => .fault

def reserve (i dst : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.size n, s) =>
    match dst, take s dst with
    | 2, some (.vec b, s) =>
      .reserve b n (fun ok b => put s dst (.vec b) (fun s => put s i (.flag ok) next))
    | _, _ => .fault
  | _ => .fault

def negate (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.flag b, s) => put s i (.flag (!b)) next
  | _ => .fault

def branch (arg : Operand) (yes no : List Step) : Step := fun src next s =>
  match read s arg with
  | some (.flag b, s) => block (if b then yes else no) src next s
  | _ => .fault

def extend (dst : Nat) : Step := fun src next s =>
  match dst, take s dst with
  | 2, some (.vec b, s) => .extend b src (fun b => put s dst (.vec b) next)
  | _, _ => .fault

def wrap (i : Nat) (arg : Operand) : Step := fun _ next s =>
  match read s arg with
  | some (.vec b, s) => put s i (.string b) next
  | _ => .fault

def variant (i tag : Nat) (arg : Operand) : Step := fun _ next s =>
  match tag, read s arg with
  | 0, some (.string b, s) => put s i (.result (some b)) next
  | 1, some (.error, s) => put s i (.result none) next
  | _, _ => .fault

def release (i : Nat) : Step := fun _ next s =>
  match take s i with
  | some (.vec b, s) => .drop b (next s)
  | _ => .fault

def exit (arg : Operand) : Step := fun _ _ s =>
  match read s arg with
  | some (.result out, s) =>
    if s.all (fun slot => copyable slot.2) then .done out else .fault
  | _ => .fault

def tryClone : List Step :=
@clone@

def tryFrom : List Step :=
@from@

def start (body : List Step) (src : List UInt8) := block body src (fun _ => .fault) []

theorem same : tryFrom = tryClone := by rfl

theorem control (src : List UInt8) :
    start tryClone src = .reserve ⟨none, 0, []⟩ src.length (fun ok b =>
      if ok then .extend b src (fun out => .done (some out)) else .drop b (.done none)) := by
  apply congrArg (Trace.reserve ⟨none, 0, []⟩ src.length)
  funext ok b
  cases ok <;> rfl

abbrev Output := Option (Option Bytes × List Nat)

-- Reserve a fresh vector. Only allocation attempts consume failure indices.
-- The outer option distinguishes a guard fault from an allocation error.
def resolve (f : Nat) : Trace → Output
  | .fault => none
  | .done out => some (out.map (fun b => ByteCopy.values (b.bytes.take b.len)), [])
  | .drop _ next => resolve f next
  | .reserve b n resume =>
    let r := native b (BitVec.ofNat 64 n) (RestoreClone.answer f)
    (resolve (f - r.attempts) (resume r.ok r.state)).map fun out =>
      (out.1, List.replicate r.attempts n ++ out.2)
  | .extend b src resume => do
    let (out, _) ← ByteCopy.nativeCopy b src
    resolve f (resume out)

def execute (body : List Step) (src : List UInt8) (f : Nat) : Output :=
  if src.length < 2^64 then resolve f (start body src) else none

theorem physical (src : List UInt8) (f : Nat) (fits : src.length < 2^64) :
    execute tryClone src f = RestoreClone.physical src f := by
  rw [execute, if_pos fits, control, resolve, RestoreClone.physical]
  generalize native ⟨none, 0, []⟩ (BitVec.ofNat 64 src.length) (RestoreClone.answer f) = r
  cases r with
  | mk ok b count =>
    cases ok with
    | false => simp [resolve]
    | true =>
      cases copy : ByteCopy.nativeCopy b src with
      | none => simp [resolve, copy]
      | some pair => cases pair; simp [resolve, copy]

def encode (k : Bytes) := k.map (fun n => UInt8.ofNat n.toNat)
def key (k : Bytes) (f : Nat) := execute tryClone (encode k) f
def fromSlice (k : Bytes) (f : Nat) := execute tryFrom (encode k) f

theorem cloned (k : Bytes) (f : Nat) (ok : HistoryTable.keyOK k) :
    key k f = some (RestoreClone.clone k f) := by
  obtain ⟨src, bytes, fits, ran⟩ := RestoreClone.fromKey k f ok
  have back : encode k = src := by
    rw [← bytes]
    simp [encode, ByteCopy.values, List.map_map, Function.comp_def]
  rw [key, back, physical src f fits, ran]

theorem converted (k : Bytes) (f : Nat) (ok : HistoryTable.keyOK k) :
    fromSlice k f = some (RestoreClone.clone k f) := by
  rw [fromSlice, same]
  exact cloned k f ok

@controls@

-- Compare the changed instruction streams with the same nonempty
-- input. With a zero reservation the extension hits its capacity guard.
-- Omitting the extension instead returns a present but empty String.
theorem changedCopy :
    execute tryClone [97] 0 = some (some [97], [1]) ∧
    execute shortReserve [97] 0 = none ∧
    execute missingCopy [97] 0 = some (some [], [1]) := by decide +kernel

-- The reversed test drops even a successfully allocated destination.
-- Skipping the denial cleanup leaves an owner live at the error exit.
theorem changedControl :
    execute backwards [97] 0 = some (none, [1]) ∧
    execute tryClone [97] 1 = some (none, [1]) ∧
    execute missingDrop [97] 1 = none := by decide +kernel

-- Neither copying an owner nor packaging a String as AllocError is legal.
theorem changedResult :
    execute duplicateOwner [97] 0 = none ∧
    execute wrongResult [97] 0 = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``same
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``physical
  checkNativeProofAxioms ``cloned
  checkNativeProofAxioms ``converted
  checkNativeProofAxioms ``changedCopy
  checkNativeProofAxioms ``changedControl
  checkNativeProofAxioms ``changedResult

end NativeProof.CloneCore
