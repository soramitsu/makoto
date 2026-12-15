import HistoryTable

/-!
The table is borrowed exclusively by register 0. A public insertion
takes ownership of its arguments. A removal borrows its key. The
interpreter checks the returned payload and consumes every owned local
exactly once, including the empty vector left after extraction.
-/
namespace NativeProof.MutationCore
open GetAllocation (Bytes)

inductive Trace where
  | fault
  | done (r : Except Unit (Option Bytes))
  | hash (k : Bytes) (next : Nat → Trace)
  | find (slot : Nat) (k : Bytes) (next : Option Nat → Trace)
  | replace (slot i : Nat) (v : Bytes) (next : Bytes → Trace)
  | erase (slot i : Nat) (next : Bytes × Bytes → Trace)
  | append (slot : Nat) (e : Bytes × Bytes) (next : Bool → Trace)

def expected (k : Bytes) (v : Option Bytes) : Trace :=
  .hash k fun slot =>
    if slot < 4 then
      .find slot k fun pos =>
        match pos, v with
        | some i, some data => .replace slot i data (fun old => .done (.ok (some old)))
        | some i, none => .erase slot i (fun e => .done (.ok (some e.2)))
        | none, some data => .append slot (k, data) (fun ok =>
            if ok then .done (.ok none) else .done (.error ()))
        | none, none => .done (.ok none)
    else .fault

-- Register 0 is the exclusive reference to the table. Places that
-- project a bucket must use a checked slot, never an entry index.
inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)

inductive Value where
  | borrowed (k : Bytes)
  | key (k : Bytes)
  | data (v : Bytes)
  | pair (e : Bytes × Bytes)
  | index (i : Nat)
  | slot (i : Nat)
  | found (i : Option Nat)
  | flag (b : Bool)
  | error
  | prior (v : Option Bytes)
  | reply (r : Except Unit (Option Bytes))

def copyable : Value → Bool
  | .index _ | .slot _ | .found _ | .flag _ | .error => true
  | _ => false

abbrev Slots := List (Nat × Value)
abbrev Next := Slots → Trace
abbrev Step := Next → Next

def block : List Step → Step
  | [], next => next
  | op :: ops, next => op (block ops next)

def checked (next : Next) : Option Slots → Trace
  | some s => next s
  | none => .fault

def put (s : Slots) (i : Nat) (v : Value) : Option Slots := do
  if i = 0 ∨ (s.lookup i).isSome then failure
  return (i,v) :: s

def clear (i : Nat) : Slots → Slots
  | [] => []
  | (j,x) :: rest => if i = j then rest else (j,x) :: clear i rest

def read (s : Slots) : Operand → Option (Value × Slots)
  | .move i => do
    let x ← s.lookup i
    let .borrowed _ := x | return (x, clear i s)
    failure
  | .copy i => do
    let x ← s.lookup i
    if copyable x then return (x,s) else failure

def assign (dst : Nat) (arg : Operand) : Step := fun next s => checked next do
  let (v,s) ← read s arg
  put s dst v

def release (i : Nat) : Step := fun next s => checked next do
  match ← read s (.move i) with
  | (.key _,rest) | (.pair _,rest) => return rest
  | _ => failure

def pack (dst : Nat) (key data : Operand) : Step := fun next s => checked next do
  let (.key k,s) ← read s key | failure
  let (.data v,s) ← read s data | failure
  put s dst (.pair (k,v))

def present (dst : Nat) (arg : Operand) : Step := fun next s => checked next do
  let (.data v,s) ← read s arg | failure
  put s dst (.prior (some v))

def absent (dst : Nat) : Step := fun next s => checked next (put s dst (.prior none))
def allocError (dst : Nat) : Step := fun next s => checked next (put s dst .error)

def result (dst tag : Nat) (arg : Operand) : Step := fun next s => checked next do
  let (v,s) ← read s arg
  match tag,v with
  | 0, .prior old => put s dst (.reply (.ok old))
  | 1, .error => put s dst (.reply (.error ()))
  | _, _ => failure

def negate (dst : Nat) (arg : Operand) : Step := fun next s => checked next do
  let (.flag b,s) ← read s arg | failure
  put s dst (.flag (!b))

def branch (arg : Operand) (yes no : List Step) : Step := fun next s =>
  match read s arg with
  | some (.flag cond, rest) => block (if cond then yes else no) next rest
  | _ => .fault

def select (arg : Operand) (dst : Nat) (yes no : List Step) : Step := fun next s =>
  match read s arg with
  | some (.found (some j),rest) => checked (block yes next) (put rest dst (.index j))
  | some (.found none,rest) => block no next rest
  | _ => .fault

def borrow (s : Slots) (i : Nat) : Option Bytes := do
  match ← s.lookup i with
  | .borrowed k | .key k => return k
  | _ => failure

def hashKey (dst key : Nat) : Step := fun next s =>
  match borrow s key with
  | some k => .hash k (fun i => checked next (put s dst (.index i)))
  | none => .fault

def bounds (dst : Nat) (arg : Operand) : Step := fun next s =>
  match read s arg with
  | some (.index i,rest) => if i < 4 then checked next (put rest dst (.slot i)) else .fault
  | _ => .fault

def findKey (dst slot key : Nat) : Step := fun next s =>
  match s.lookup slot, borrow s key with
  | some (.slot i), some k => .find i k (fun j => checked next (put s dst (.found j)))
  | _, _ => .fault

def replaceAt (dst slot : Nat) (pos data : Operand) : Step := fun next s =>
  match s.lookup slot, read s pos with
  | some (.slot i), some (.index j,rest) =>
    match read rest data with
    | some (.data v,out) => .replace i j v (fun old => checked next (put out dst (.data old)))
    | _ => .fault
  | _, _ => .fault

def eraseAt (dst slot : Nat) (pos : Operand) : Step := fun next s =>
  match s.lookup slot, read s pos with
  | some (.slot i), some (.index j,rest) =>
    .erase i j (fun e => checked next (put rest dst (.pair e)))
  | _, _ => .fault

def appendAt (dst slot : Nat) (arg : Operand) : Step := fun next s =>
  match s.lookup slot, read s arg with
  | some (.slot i), some (.pair e,rest) =>
    .append i e (fun ok => checked next (put rest dst (.flag ok)))
  | _, _ => .fault

def empty (dst : Nat) : Step := fun next s => checked next (put s dst (.data []))

-- mem_replace moves the old vector out of the removed entry. The entry
-- remains owned, with its original key and a fresh empty vector.
def swap (dst entry : Nat) (arg : Operand) : Step := fun next s => checked next do
  let (.data v,s) ← read s arg | failure
  let (.pair e,s) ← read s (.move entry) | failure
  let s ← put s entry (.pair (e.1,v))
  put s dst (.data e.2)

def exhausted (s : Slots) : Bool :=
  s.all (fun p => match p.2 with | .borrowed _ => true | v => copyable v)

-- The option returned by remove is lifted to the same observation
-- type as try_insert. Only the latter may report allocation failure.
def exit (arg : Operand) : Step := fun _ s =>
  match read s arg with
  | some (.reply r,rest) => if exhausted rest then .done r else .fault
  | some (.prior v,rest) => if exhausted rest then .done (.ok v) else .fault
  | _ => .fault

def insertBody : List Step :=
@insert@

def removeBody : List Step :=
@remove@

def initial (k : Bytes) : Option Bytes → Slots
  | some v => [(1,.key k), (2,.data v)]
  | none => [(1,.borrowed k)]

def run (body : List Step) (k : Bytes) (v : Option Bytes) : Trace :=
  block body (fun _ => .fault) (initial k v)

def start (k : Bytes) (v : Option Bytes) : Trace :=
  run (if v.isSome then insertBody else removeBody) k v

-- Each method uses the same prefix from its first local onwards.
private def base (v : Option Bytes) := if v.isSome then 3 else 2

private def ready (k : Bytes) (v : Option Bytes) (i slot : Nat) : Slots :=
  (i+2,.slot slot) :: (i+1,.index slot) :: (i,.index slot) :: initial k v

private def searched (k : Bytes) (v : Option Bytes) (i slot : Nat) (pos : Option Nat) : Slots :=
  (i+3,.found pos) :: ready k v i slot

private theorem hashCheck (k : Bytes) (v : Option Bytes) (i : Nat) (h : i = base v)
    (rest : List Step) (next : Next) :
    block (hashKey i 1 :: assign (i+1) (.copy i) :: bounds (i+2) (.copy (i+1)) :: rest)
      next (initial k v) =
    .hash k (fun slot => if slot < 4 then block rest next (ready k v i slot) else .fault) := by
  subst i
  cases v <;> rfl

private theorem search (k : Bytes) (v : Option Bytes) (i slot : Nat) (h : i = base v)
    (yes no rest : List Step) (next : Next) :
    block (findKey (i+3) (i+2) 1 :: select (.copy (i+3)) (i+5) yes no :: rest)
      next (ready k v i slot) =
    .find slot k (fun pos => match pos with
      | some j => block yes (block rest next) ((i+5,.index j) :: searched k v i slot (some j))
      | none => block no (block rest next) (searched k v i slot none)) := by
  subst i
  cases v <;> apply congrArg (Trace.find slot k) <;> funext pos <;> cases pos <;> rfl

private theorem secondCheck (slot : Nat) (valid : slot < 4) (dst src : Nat) (s : Slots)
    (known : s.lookup src = some (.index slot)) (rest : List Step) (next : Next) :
    block (bounds dst (.copy src) :: rest) next s =
      checked (block rest next) (put s dst (.slot slot)) := by
  simp [block, bounds, read, known, copyable, valid]

private theorem insertion (k v : Bytes) :
    run insertBody k (some v) = expected k (some v) := by
  rw [run, insertBody, hashCheck k (some v) 3 rfl, expected]
  apply congrArg (Trace.hash k)
  funext slot
  split
  next valid =>
    rw [search k (some v) 3 slot rfl]
    apply congrArg (Trace.find slot k)
    funext pos
    cases pos with
    | none =>
      dsimp only
      rw [secondCheck slot valid _ _ _ rfl]
      apply congrArg (Trace.append slot (k,v))
      funext ok
      cases ok <;> rfl
    | some j =>
      dsimp only
      rw [secondCheck slot valid _ _ _ rfl]
      rfl
  next => rfl

private theorem removal (k : Bytes) :
    run removeBody k none = expected k none := by
  rw [run, removeBody, hashCheck k none 2 rfl, expected]
  apply congrArg (Trace.hash k)
  funext slot
  split
  next valid =>
    rw [search k none 2 slot rfl]
    apply congrArg (Trace.find slot k)
    funext pos
    cases pos with
    | none => rfl
    | some j =>
      dsimp only
      rw [secondCheck slot valid _ _ _ rfl]
      rfl
  next => rfl

theorem control (k : Bytes) (v : Option Bytes) : start k v = expected k v := by
  cases v with
  | none => exact removal k
  | some v => exact insertion k v

run_cmd checkNativeProofAxioms ``control

@controls@

private def collision : SearchRead.Chain :=
  [([63], [2]), ([67], [3]), ([71], [4]), ([75], [5])]

private def other : SearchRead.Chain := [([63], [2])]

-- Evaluate the search with the arguments supplied by the changed caller.
-- Both erroneous accesses are in bounds and return the wrong payload.
private def answer (body : List Step) (v : Option Bytes) (xs : SearchRead.Chain) : Option Trace := do
  let .hash k next := run body [67] v | failure
  guard (k = [67])
  let slot ← SearchExecution.hash k
  let .find arg q found := next slot | failure
  guard (slot = 3 ∧ arg = slot ∧ q = k)
  let pos ← SearchExecution.locate xs q
  return found pos

theorem reachable :
    SearchRead.bucket [67] = 3 ∧
    (∀ e ∈ collision, SearchRead.bucket e.1 = 3) ∧
    SearchRead.find collision [67] = some 1 ∧
    SearchRead.find other [67] = none ∧
    SearchExecution.hash [67] = some 3 ∧
    SearchExecution.locate collision [67] = some (some 1) ∧
    SearchExecution.locate other [67] = some none ∧
    collision[1]? = some ([67], [3]) ∧ collision[3]? = some ([75], [5]) := by
  decide +kernel

-- A valid bucket number can point at the wrong entry in that bucket.
-- Distinguish this error from a missing bound, which faults before erase.
theorem wrongIndex :
    answer wrongReplace (some [7]) collision =
      some (.replace 3 3 [7] (fun old => .done (.ok (some old)))) ∧
    answer wrongErase none collision =
      some (.erase 3 3 (fun e => .done (.ok (some e.2)))) ∧
    answer missingBound none collision = some .fault := by
  exact ⟨rfl, rfl, rfl⟩

-- Losing the insertion key or the removed pair leaves a live owner
-- at exit. Reading the old vector without the exchange is also invalid.
theorem leakedOwner :
    answer missingKeyDrop (some [7]) collision =
      some (.replace 3 1 [7] (fun _ => .fault)) ∧
    answer missingPairDrop none collision = some (.erase 3 1 (fun _ => .fault)) ∧
    answer missingExchange none collision = some (.erase 3 1 (fun _ => .fault)) := by
  exact ⟨rfl, rfl, rfl⟩

theorem wrongAppend :
    answer copiedEntry (some [7]) other = some .fault ∧
    answer ignoredDenial (some [7]) other =
      some (.append 3 ([67],[7]) (fun _ => .done (.ok none))) := by
  refine ⟨rfl, ?_⟩
  apply congrArg some
  apply congrArg (Trace.append 3 ([67],[7]))
  funext ok
  cases ok <;> rfl

run_cmd do
  checkNativeProofAxioms ``reachable
  checkNativeProofAxioms ``wrongIndex
  checkNativeProofAxioms ``leakedOwner
  checkNativeProofAxioms ``wrongAppend

end NativeProof.MutationCore
