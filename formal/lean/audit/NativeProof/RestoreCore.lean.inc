import HistoryRun

/-!
Interpret the executable Core block of restore_into. All calls yield
their actual arguments and a continuation, including calls whose result
payload is discarded. Locals with owned payloads cannot be copied,
overwritten, used after a move, or left live on return.
-/
namespace NativeProof.RestoreCore
open GetAllocation

inductive Trace where
  | fault
  | done (ok : Bool)
  | clone (k : Bytes) (resume : Bool → Trace)
  | copy (v : Bytes) (resume : Bool → Trace)
  | insert (k v : Bytes) (resume : Except Unit (Option Bytes) → Trace)
  | remove (k : Bytes) (resume : Option Bytes → Trace)

inductive Place where
  | reg (id : Nat)
  | field (base variant index : Nat)

inductive Operand where
  | move (id : Nat)
  | copy (id : Nat)
  | unit

inductive Value where
  | key (data : Bytes)
  | vec (data : Bytes)
  | cloned (data : Bytes) (ok : Bool)
  | copied (data : Bytes) (ok : Bool)
  | inserted (r : Except Unit (Option Bytes))
  | removed (old : Option Bytes)
  | tag (value : Nat)
  | reply (ok : Bool)
  | error
  | unit

def copyable : Value → Bool
  | .tag _ | .reply _ | .error | .unit => true
  | _ => false

-- Register 0 is the exclusive table reference. Registers 1 and 2
-- are loans. None of these three slots can be consumed or rebound.
structure Frame where
  key : Bytes
  prev : Option Bytes
  slots : List (Nat × Value)

def erase (i : Nat) : List (Nat × Value) → List (Nat × Value)
  | [] => []
  | (j, x) :: rest => if i = j then rest else (j, x) :: erase i rest

def put (s : Frame) (i : Nat) (x : Value) : Option Frame := do
  if i ≤ 2 ∨ (s.slots.lookup i).isSome then failure
  return { s with slots := (i, x) :: s.slots }

def take (s : Frame) (i : Nat) : Option (Value × Frame) := do
  let x ← s.slots.lookup i
  return (x, { s with slots := erase i s.slots })

def read (s : Frame) : Operand → Option (Value × Frame)
  | .move i => take s i
  | .copy i => do
    let x ← s.slots.lookup i
    if copyable x then return (x, s) else failure
  | .unit => some (.unit, s)

def borrowKey (s : Frame) : Place → Option Bytes
  | .reg 1 => some s.key
  | .reg i => do
    let .key data ← s.slots.lookup i | failure
    return data
  | _ => none

def borrowVec (s : Frame) : Place → Option Bytes
  | .field 2 1 0 => s.prev
  | .reg i => do
    let .vec data ← s.slots.lookup i | failure
    return data
  | _ => none

def tag (s : Frame) : Place → Option Nat
  | .reg 2 => some (if s.prev.isSome then 1 else 0)
  | .reg i => do
    match ← s.slots.lookup i with
    | .inserted (.ok _) => return 0
    | .inserted (.error _) => return 1
    | _ => failure
  | _ => none

abbrev Next := Frame → Trace
abbrev Step := Next → Next

def checked (next : Next) : Option Frame → Trace
  | none => .fault
  | some s => next s

def block : List Step → Step
  | [], next => next
  | step :: rest, next => step (block rest next)

def assign (dst : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  put s dst x

def tagOf (dst : Nat) (p : Place) : Step := fun next s => checked next do
  let n ← tag s p
  put s dst (.tag n)

def checkTag (p : Place) (n : Nat) : Step := fun next s =>
  if tag s p = some n then next s else .fault

-- The only load through a result projection is of the copyable AllocError.
def fetch (dst : Nat) (p : Place) : Step := fun next s => checked next do
  let .field i 1 0 := p | failure
  let .inserted (.error _) ← s.slots.lookup i | failure
  put s dst .error

def result (dst index : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match index, x with
  | 0, .unit => put s dst (.reply true)
  | 1, .error => put s dst (.reply false)
  | _, _ => failure

def release (p : Place) : Step := fun next s => checked next do
  let .reg i := p | failure
  let (x, s) ← take s i
  if copyable x then failure else return s

-- Success and failure both bypass the remaining block. The compiler
-- has to account for every outstanding owned local before either exit.
def exit (op : Operand) : Step := fun _ s =>
  match read s op with
  | some (.reply ok, s) =>
    if s.slots.all (fun slot => copyable slot.2) then .done ok else .fault
  | _ => .fault

def cloneKey (dst : Nat) (p : Place) : Step := fun next s =>
  match borrowKey s p with
  | none => .fault
  | some k => .clone k fun ok => checked next (put s dst (.cloned k ok))

def copyBytes (dst : Nat) (p : Place) : Step := fun next s =>
  match borrowVec s p with
  | none => .fault
  | some v => .copy v fun ok => checked next (put s dst (.copied v ok))

def insertArgs (s : Frame) (key value : Operand) : Option (Bytes × Bytes × Frame) := do
  let (.key k, s) ← read s key | failure
  let (.vec v, s) ← read s value | failure
  return (k, v, s)

def insertInto (dst : Nat) (target : Place) (key value : Operand) : Step := fun next s =>
  match target, insertArgs s key value with
  | .reg 0, some (k, v, rest) =>
    .insert k v fun r => checked next (put rest dst (.inserted r))
  | _, _ => .fault

def removeFrom (dst : Nat) (target src : Place) : Step := fun next s =>
  match target, borrowKey s src with
  | .reg 0, some k => .remove k fun old => checked next (put s dst (.removed old))
  | _, _ => .fault

inductive Pattern where
  | tag (n : Nat)
  | bind (tag id : Nat)
  | wild

def unpack : Value → Option (Nat × Value)
  | .cloned k true => some (0, .key k)
  | .copied v true => some (0, .vec v)
  | .cloned _ false | .copied _ false => some (1, .error)
  | _ => none

def dispatch (next : Next) (s : Frame) (x : Value) : List (Pattern × List Step) → Trace
  | [] => .fault
  | (pat, steps) :: rest =>
    match pat, x with
    | .tag a, .tag b =>
      if a = b then block steps next s else dispatch next s x rest
    | .wild, .tag _ => block steps next s
    | .bind a i, _ =>
      match unpack x with
      | some (b, y) =>
        if a = b then checked (block steps next) (put s i y) else dispatch next s x rest
      | none => .fault
    | _, _ => .fault

def branch (op : Operand) (arms : List (Pattern × List Step)) : Step := fun next s =>
  match read s op with
  | none => .fault
  | some (x, rest) => dispatch next rest x arms

def body : List Step :=
@body@

def run (code : List Step) (k : Bytes) (v : Option Bytes) : Trace :=
  block code (fun _ => .fault) ⟨k, v, []⟩

def start (k : Bytes) (v : Option Bytes) : Trace := run body k v

-- Stop normalization at a call, branch or cleanup boundary. Each lemma
-- passes an arbitrary remaining block and continuation through unchanged.
private theorem requestClone (k : Bytes) (v : Option Bytes) (rest : List Step) (next : Next) :
    block (cloneKey 3 (.reg 1) :: rest) next ⟨k, v, []⟩ =
      .clone k (fun ok => block rest next ⟨k, v, [(3, .cloned k ok)]⟩) := by rfl

private theorem afterClone (k : Bytes) (v : Option Bytes) (ok : Bool)
    (err rest : List Step) (next : Next) :
    block (assign 4 (.move 3) ::
           branch (.move 4) [(.bind 0 5, []), (.bind 1 6, err)] :: rest)
        next ⟨k, v, [(3, .cloned k ok)]⟩ =
      if ok then block rest next ⟨k, v, [(5, .key k)]⟩
      else block err (block rest next) ⟨k, v, [(6, .error)]⟩ := by cases ok <;> rfl

private theorem previous (k : Bytes) (v : Option Bytes)
    (present absent rest : List Step) (next : Next) :
    block (assign 8 (.move 5) :: tagOf 10 (.reg 2) ::
           branch (.copy 10) [(.tag 1, present), (.wild, absent)] :: rest)
        next ⟨k, v, [(5, .key k)]⟩ =
      match v with
      | none => block absent (block rest next) ⟨k, none, [(10, .tag 0), (8, .key k)]⟩
      | some x => block present (block rest next) ⟨k, some x, [(10, .tag 1), (8, .key k)]⟩ := by
  cases v <;> rfl

private theorem requestRemove (k : Bytes) (rest : List Step) (next : Next) :
    block (removeFrom 22 (.reg 0) (.reg 8) :: rest) next
        ⟨k, none, [(10, .tag 0), (8, .key k)]⟩ =
      .remove k (fun old => block rest next
        ⟨k, none, [(22, .removed old), (10, .tag 0), (8, .key k)]⟩) := by rfl

private theorem discardRemoved (k : Bytes) (old : Option Bytes) (rest : List Step) (next : Next) :
    block (assign 23 (.move 22) :: result 24 0 .unit :: release (.reg 23) :: rest)
        next ⟨k, none, [(22, .removed old), (10, .tag 0), (8, .key k)]⟩ =
      block rest next ⟨k, none, [(24, .reply true), (10, .tag 0), (8, .key k)]⟩ := by rfl

private theorem requestCopy (k v : Bytes) (rest : List Step) (next : Next) :
    block (checkTag (.reg 2) 1 :: copyBytes 11 (.field 2 1 0) :: rest)
        next ⟨k, some v, [(10, .tag 1), (8, .key k)]⟩ =
      .copy v (fun ok => block rest next
        ⟨k, some v, [(11, .copied v ok), (10, .tag 1), (8, .key k)]⟩) := by rfl

private theorem afterCopy (k v : Bytes) (ok : Bool) (err rest : List Step) (next : Next) :
    block (assign 12 (.move 11) ::
           branch (.move 12) [(.bind 0 13, []), (.bind 1 14, err)] :: rest)
        next ⟨k, some v, [(11, .copied v ok), (10, .tag 1), (8, .key k)]⟩ =
      if ok then block rest next ⟨k, some v, [(13, .vec v), (10, .tag 1), (8, .key k)]⟩
      else block err (block rest next) ⟨k, some v, [(14, .error), (10, .tag 1), (8, .key k)]⟩ := by
  cases ok <;> rfl

private theorem requestInsert (k v : Bytes) (rest : List Step) (next : Next) :
    block (assign 16 (.move 13) :: insertInto 17 (.reg 0) (.move 8) (.move 16) :: rest)
        next ⟨k, some v, [(13, .vec v), (10, .tag 1), (8, .key k)]⟩ =
      .insert k v (fun r => block rest next ⟨k, some v, [(17, .inserted r), (10, .tag 1)]⟩) := by rfl

private theorem afterInsert (k v : Bytes) (r : Except Unit (Option Bytes))
    (ok err rest : List Step) (next : Next) :
    block (assign 18 (.move 17) :: tagOf 20 (.reg 18) ::
           branch (.copy 20) [(.tag 0, ok), (.wild, err)] :: rest)
        next ⟨k, some v, [(17, .inserted r), (10, .tag 1)]⟩ =
      match r with
      | .ok _ => block ok (block rest next)
        ⟨k, some v, [(20, .tag 0), (18, .inserted r), (10, .tag 1)]⟩
      | .error _ => block err (block rest next)
        ⟨k, some v, [(20, .tag 1), (18, .inserted r), (10, .tag 1)]⟩ := by
  cases r <;> rfl

private theorem readError (k v : Bytes) (e : Unit) (rest : List Step) (next : Next) :
    block (checkTag (.reg 18) 1 :: fetch 21 (.field 18 1 0) :: rest) next
        ⟨k, some v, [(20, .tag 1), (18, .inserted (.error e)), (10, .tag 1)]⟩ =
      block rest next
        ⟨k, some v, [(21, .error), (20, .tag 1), (18, .inserted (.error e)), (10, .tag 1)]⟩ := by rfl

/-- Exact observable call tree, with no assumptions about the replies.
No branch faults or leaves an unconsumed owned local at the exit. -/
theorem control (k : Bytes) (v : Option Bytes) :
    start k v =
      .clone k (fun cloned =>
        if cloned then
          match v with
          | none => .remove k (fun _ => .done true)
          | some bytes => .copy bytes (fun copied =>
            if copied then
              .insert k bytes (fun r => match r with
                | .ok _ => .done true
                | .error _ => .done false)
            else .done false)
        else .done false) := by
  rw [start, run, body, requestClone]
  apply congrArg (Trace.clone k)
  funext cloned
  rw [afterClone]
  cases cloned with
  | false => rfl
  | true =>
    simp only [↓reduceIte, previous]
    cases v with
    | none =>
      simp only [requestRemove, discardRemoved]
      rfl
    | some bytes =>
      simp only [requestCopy, afterCopy]
      apply congrArg (Trace.copy bytes)
      funext copied
      cases copied with
      | false => rfl
      | true =>
        simp only [↓reduceIte, requestInsert, afterInsert]
        apply congrArg (Trace.insert k bytes)
        funext r
        cases r with
        | ok old => rfl
        | error e =>
          simp only [readError]
          rfl

-- These candidates are projected from edited Core. The reply sequence
-- must match all effects up to the tested point. An interpreter fault
-- after those calls is distinct from a missing or unexpected call.
@edits@

private inductive Answer where
  | cloned (ok : Bool)
  | copied (ok : Bool)
  | inserted (r : Except Unit (Option Bytes))
  | removed (old : Option Bytes)

private def reply : List Answer → Trace → Option Trace
  | [], tr => some tr
  | .cloned b :: rest, .clone _ resume => reply rest (resume b)
  | .copied b :: rest, .copy _ resume => reply rest (resume b)
  | .inserted r :: rest, .insert _ _ resume => reply rest (resume r)
  | .removed v :: rest, .remove _ resume => reply rest (resume v)
  | _, _ => none

theorem cloneFailureMasked (k : Bytes) (v : Option Bytes) :
    reply [.cloned false] (run maskClone k v) = some (.done true) := by
  simp only [run, maskClone, requestClone, afterClone, reply, Bool.false_eq_true, ↓reduceIte]
  rfl

-- Reversing the previous-value test sends a present value to removal.
-- Existentially bind the rest of the computation to isolate the first
-- observable divergence before any table reply is supplied.
theorem wrongOperation (k v : Bytes) :
    ∃ resume, reply [.cloned true] (run wrongTag k (some v)) = some (.remove k resume) := by
  simp only [run, wrongTag, requestClone, afterClone, reply, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem missingKeyDrop (k v : Bytes) :
    reply [.cloned true, .copied false] (run leakKey k (some v)) = some .fault := by
  simp only [run, leakKey, requestClone, afterClone, previous, requestCopy, afterCopy, reply,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem forbiddenKeyCopy (k v : Bytes) :
    reply [.cloned true, .copied true] (run copyOwner k (some v)) = some .fault := by
  simp only [run, copyOwner, requestClone, afterClone, previous, requestCopy, afterCopy, reply,
    ↓reduceIte]
  rfl

theorem insertFailureMasked (k v : Bytes) :
    reply [.cloned true, .copied true, .inserted (.error ())] (run maskInsert k (some v)) =
      some (.done true) := by
  simp only [run, maskInsert, requestClone, afterClone, previous, requestCopy, afterCopy,
    requestInsert, afterInsert, readError, reply, ↓reduceIte]
  rfl

theorem missingRemovedDrop (k old : Bytes) :
    reply [.cloned true, .removed (some old)] (run leakRemoved k none) = some .fault := by
  simp only [run, leakRemoved, requestClone, afterClone, previous, requestRemove, reply, ↓reduceIte]
  rfl

run_cmd do
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``cloneFailureMasked
  checkNativeProofAxioms ``wrongOperation
  checkNativeProofAxioms ``missingKeyDrop
  checkNativeProofAxioms ``forbiddenKeyCopy
  checkNativeProofAxioms ``insertFailureMasked
  checkNativeProofAxioms ``missingRemovedDrop

end NativeProof.RestoreCore
