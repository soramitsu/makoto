import HistoryOwnership
namespace NativeProof.EditCore
open GetAllocation hiding Event
open HistoryRun HistoryOwnership

inductive Trace where
  | fault
  | done (reply : Reply) (effect : Event)
  | depth (next : Option Nat → Trace)
  | key (k : Bytes) (next : Bool → Trace)
  | copy (v : Bytes) (next : Bool → Trace)
  | saved (k : Bytes) (next : Except Unit (Option Bytes) → Trace)
  | box (n : Node) (next : Bool → Trace)
  | insert (k v : Bytes) (next : Except Unit (Option Bytes) → Trace)
  | remove (k : Bytes) (next : Option Bytes → Trace)

def refused : Trace := .done .error .stay

def putBox (k v : Bytes) (d : Nat) (old : Option Bytes) : Trace :=
  let node := Node.mk k old d
  .box node (fun granted => if granted then
    .insert k v (fun r => match r with
      | .ok _ => .done .put (.link node)
      | .error _ => .done .error .discard)
    else refused)

def deleteBox (k : Bytes) (d : Nat) : Trace :=
  .box ⟨k, none, d⟩ (fun granted => if granted then
    .remove k (fun old => .done (if old.isSome then .yes else .no) (.link ⟨k, old, d⟩))
    else refused)

def prepared (k : Bytes) (v : Option Bytes) (d : Nat) : Trace :=
  match v with
  | none => deleteBox k d
  | some data => .copy data (fun copied => if copied then
      .saved k (fun r => match r with
        | .ok old => putBox k data d old
        | .error _ => refused)
      else refused)

def withKeys (k : Bytes) (v : Option Bytes) (d : Nat) : Trace :=
  .key k (fun main => if main then
    .key k (fun saved => if saved then prepared k v d else refused)
    else refused)

def expected (k : Bytes) (v : Option Bytes) : Trace :=
  .depth (fun cap => match cap with
    | none => refused
    | some d => withKeys k v d)


/-! The store and slice arguments are loans. Kept locals carry either
copyable data or an owned payload. Moving consumes the local. A drop
of the previous-value field leaves a hole in the box until assignment.

The table's contents are supplied by the effect handler. Its identity
is tracked separately so that a caller cannot return a temporary empty
table in place of the table updated by insert or remove. -/

inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)
  | flag (b : Bool)
  | unit

inductive Place where
  | reg (i : Nat)
  | field (base index : Nat)
  | boxed (base index : Nat)
  | payload (base variant index : Nat)

inductive MapId where
  | original
  | temporary

inductive Temp where
  | absent
  | live
  | released

inductive Value where
  | count (d : Option Nat)
  | level (d : Nat)
  | keyResult (k : Bytes) (ok : Bool)
  | copyResult (v : Bytes) (ok : Bool)
  | answer (r : Except Unit (Option Bytes))
  | key (k : Bytes)
  | vec (v : Bytes)
  | prior (old : Option Bytes)
  | emptyTail
  | raw (n : Node)
  | node (n : Node)
  | allocated (n : Node) (ok : Bool)
  | box (n : Node)
  | hole (k : Bytes) (d : Nat)
  | table (id : MapId)
  | tag (n : Nat)
  | error
  | flag (b : Bool)
  | unit
  | reply (r : Reply)

def copyable : Value → Bool
  | .count _ | .level _ | .tag _ | .error | .flag _ | .unit | .reply _ => true
  | _ => false

abbrev Slots := List (Nat × Value)

structure Frame where
  key : Bytes
  data : Option Bytes
  slots : Slots
  home : Option MapId := some .original
  temp : Temp := .absent
  effect : Event := .stay

def firstLocal (v : Option Bytes) : Nat := if v.isSome then 3 else 2

def fresh (k : Bytes) (v : Option Bytes) (slots : Slots) : Frame :=
  { key := k, data := v, slots }

def erase (i : Nat) : Slots → Slots
  | [] => []
  | (j, x) :: rest => if i = j then rest else (j, x) :: erase i rest

def put (s : Frame) (i : Nat) (x : Value) : Option Frame := do
  if i < firstLocal s.data ∨ (s.slots.lookup i).isSome then failure
  return { s with slots := (i, x) :: s.slots }

def take (s : Frame) (i : Nat) : Option (Value × Frame) := do
  let x ← s.slots.lookup i
  return (x, { s with slots := erase i s.slots })

def read (s : Frame) : Operand → Option (Value × Frame)
  | .move i => take s i
  | .copy i => do
    let x ← s.slots.lookup i
    if copyable x then return (x, s) else failure
  | .flag b => some (.flag b, s)
  | .unit => some (.unit, s)

def slice (s : Frame) : Place → Option Bytes
  | .reg 1 => some s.key
  | .reg 2 => s.data
  | _ => none

def borrowKey (s : Frame) : Place → Option Bytes
  | .reg i => do
    let .key k ← s.slots.lookup i | failure
    return k
  | _ => none

def tableAt (s : Frame) : Place → Option MapId
  | .field 0 0 => s.home
  | .reg i => do
    let .table id ← s.slots.lookup i | failure
    return id
  | _ => none

def tag (s : Frame) : Place → Option Nat
  | .reg i => do
    match ← s.slots.lookup i with
    | .answer (.ok _) => return 0
    | .answer (.error _) => return 1
    | .prior old => return if old.isSome then 1 else 0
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

def write (p : Place) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match p, x with
  | .field 0 0, .table id =>
    let none := s.home | failure
    return { s with home := some id }
  | .boxed i 1, .prior old =>
    let (.hole k d, s) ← take s i | failure
    put s i (.box ⟨k, old, d⟩)
  | _, _ => failure

def retire (s : Frame) : Value → Option Frame
  | .table .temporary => do
    let .live := s.temp | failure
    return { s with temp := .released }
  | .table .original | .hole .. => none
  | .box _ | .allocated _ true => do
    let .stay := s.effect | failure
    return { s with effect := .discard }
  | x => if copyable x then none else some s

def release (p : Place) : Step := fun next s => checked next do
  match p with
  | .reg i =>
    let (x, s) ← take s i
    retire s x
  | .field 0 0 =>
    let some id := s.home | failure
    retire { s with home := none } (.table id)
  | .boxed i 1 =>
    let (.box n, s) ← take s i | failure
    put s i (.hole n.key n.depth)
  | _ => failure

def tagOf (dst : Nat) (p : Place) : Step := fun next s => checked next do
  let a ← tag s p
  put s dst (.tag a)

def checkTag (p : Place) (n : Nat) : Step := fun next s =>
  if tag s p = some n then next s else .fault

def fetch (dst : Nat) (p : Place) : Step := fun next s => checked next do
  let .payload i 1 0 := p | failure
  let .answer (.error _) ← s.slots.lookup i | failure
  put s dst .error

def allocError (dst : Nat) : Step := fun next s => checked next (put s dst .error)

def result (dst variant : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match variant, x with
  | 0, .unit => put s dst (.reply .put)
  | 0, .flag b => put s dst (.reply (if b then .yes else .no))
  | 1, .error => put s dst (.reply .error)
  | _, _ => failure

def exit (op : Operand) : Step := fun _ s =>
  match read s op with
  | some (.reply r, s) =>
    match s.home, s.temp with
    | some .original, .absent | some .original, .released =>
      if s.slots.all (fun p => copyable p.2) then .done r s.effect else .fault
    | _, _ => .fault
  | _ => .fault

def depthOf (dst : Nat) (p : Place) : Step := fun next s =>
  match p with
  | .field 0 1 => .depth fun cap => checked next (put s dst (.count cap))
  | _ => .fault

def makeKey (dst : Nat) (p : Place) : Step := fun next s =>
  match slice s p with
  | some k => .key k fun ok => checked next (put s dst (.keyResult k ok))
  | none => .fault

def copyBytes (dst : Nat) (p : Place) : Step := fun next s =>
  match slice s p with
  | some v => .copy v fun ok => checked next (put s dst (.copyResult v ok))
  | none => .fault

def loadSaved (dst : Nat) (m k : Place) : Step := fun next s =>
  match tableAt s m, borrowKey s k with
  | some .original, some key => .saved key fun r => checked next (put s dst (.answer r))
  | _, _ => .fault

def noValue (dst : Nat) : Step := fun next s => checked next (put s dst (.prior none))

def noTail (dst : Nat) : Step := fun next s => checked next (put s dst .emptyTail)

def makeNode (dst : Nat) (key old tail level : Operand) : Step := fun next s => checked next do
  let (.key k, s) ← read s key | failure
  let (.prior previous, s) ← read s old | failure
  let (.emptyTail, s) ← read s tail | failure
  let (.level d, s) ← read s level | failure
  put s dst (.raw ⟨k, previous, d⟩)

def coerce (dst : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.raw n, s) ← read s op | failure
  put s dst (.node n)

def makeBox (dst : Nat) (op : Operand) : Step := fun next s =>
  match read s op with
  | some (.node n, rest) => .box n fun ok => checked next (put rest dst (.allocated n ok))
  | _ => .fault

def newMap (dst : Nat) : Step := fun next s => checked next do
  let .absent := s.temp | failure
  put { s with temp := .live } dst (.table .temporary)

def swapMap (dst : Nat) (target : Place) (op : Operand) : Step := fun next s => checked next do
  let .field 0 0 := target | failure
  let (.table id, s) ← read s op | failure
  let some old := s.home | failure
  put { s with home := some id } dst (.table old)

def insertArgs (s : Frame) (key value : Operand) : Option (Bytes × Bytes × Frame) := do
  let (.key k, s) ← read s key | failure
  let (.vec v, s) ← read s value | failure
  return (k, v, s)

def insertInto (dst : Nat) (target : Place) (key value : Operand) : Step := fun next s =>
  match tableAt s target, insertArgs s key value with
  | some .original, some (k, v, rest) =>
    .insert k v fun r => checked next (put rest dst (.answer r))
  | _, _ => .fault

def removeFrom (dst : Nat) (target src : Place) : Step := fun next s =>
  match tableAt s target, borrowKey s src with
  | some .original, some k => .remove k fun old => checked next (put s dst (.prior old))
  | _, _ => .fault

def push (store : Place) (op : Operand) : Step := fun next s => checked next do
  let .reg 0 := store | failure
  let some .original := s.home | failure
  let .stay := s.effect | failure
  let (.box n, s) ← read s op | failure
  return { s with effect := .link n }

inductive Pattern where
  | tag (n : Nat)
  | bind (tag id : Nat)
  | absent
  | wild

def unpack : Value → Option (Nat × Value)
  | .count (some d) => some (0, .level d)
  | .keyResult k true => some (0, .key k)
  | .copyResult v true => some (0, .vec v)
  | .answer (.ok old) => some (0, .prior old)
  | .count none | .keyResult _ false | .copyResult _ false | .answer (.error _) => some (1, .error)
  | .allocated n true => some (1, .box n)
  | _ => none

def dispatch (next : Next) (s : Frame) (x : Value) : List (Pattern × List Step) → Trace
  | [] => .fault
  | (pat, steps) :: rest =>
    match pat, x with
    | .tag a, .tag b =>
      if a = b then block steps next s else dispatch next s x rest
    | .wild, .tag _ | .absent, .allocated _ false => block steps next s
    | .bind a i, _ =>
      match unpack x with
      | some (b, y) =>
        if a = b then checked (block steps next) (put s i y) else dispatch next s x rest
      | none => dispatch next s x rest
    | _, _ => dispatch next s x rest

def branch (op : Operand) (arms : List (Pattern × List Step)) : Step := fun next s =>
  match read s op with
  | none => .fault
  | some (x, rest) => dispatch next rest x arms

def putBody : List Step :=
@put@

def deleteBody : List Step :=
@delete@

def run (code : List Step) (k : Bytes) (v : Option Bytes) : Trace :=
  block code (fun _ => .fault) (fresh k v [])

def start (k : Bytes) (v : Option Bytes) : Trace :=
  run (if v.isSome then putBody else deleteBody) k v

-- Both operations use the same register offsets from their first local.
-- The depth result can be copied. The two owned strings must be moved.
private def counts (i d : Nat) : Slots :=
  [(i+5, .level d), (i+2, .level d), (i+1, .count (some d)), (i, .count (some d))]

private def keys (i d : Nat) (k : Bytes) : Slots :=
  (i+17, .key k) :: (i+11, .key k) :: counts i d

private theorem getDepth (k : Bytes) (v : Option Bytes) (i : Nat) (h : i = firstLocal v)
    (rest : List Step) (next : Next) :
    block (depthOf i (.field 0 1) :: assign (i+1) (.copy i) ::
           branch (.copy (i+1)) [(.bind 0 (i+2), []),
             (.bind 1 (i+3), [result (i+4) 1 (.copy (i+3)), exit (.copy (i+4))])] ::
           assign (i+5) (.copy (i+2)) :: rest) next (fresh k v []) =
      .depth (fun cap => match cap with
        | none => refused
        | some d => block rest next (fresh k v (counts i d))) := by
  subst i
  cases v <;> apply congrArg Trace.depth <;> funext cap <;> cases cap <;> rfl

private theorem firstKey (k : Bytes) (v : Option Bytes) (i : Nat) (h : i = firstLocal v)
    (d : Nat) (rest : List Step) (next : Next) :
    block (makeKey (i+6) (.reg 1) :: assign (i+7) (.move (i+6)) ::
           branch (.move (i+7)) [(.bind 0 (i+8), []),
             (.bind 1 (i+9), [result (i+10) 1 (.copy (i+9)), exit (.copy (i+10))])] ::
           assign (i+11) (.move (i+8)) :: rest) next (fresh k v (counts i d)) =
      .key k (fun main => if main then
        block rest next (fresh k v ((i+11, .key k) :: counts i d))
        else refused) := by
  subst i
  cases v <;> apply congrArg (Trace.key k) <;> funext ok <;> cases ok <;> rfl

private theorem secondKey (k : Bytes) (v : Option Bytes) (i : Nat) (h : i = firstLocal v)
    (d : Nat) (rest : List Step) (next : Next) :
    block (makeKey (i+12) (.reg 1) :: assign (i+13) (.move (i+12)) ::
           branch (.move (i+13)) [(.bind 0 (i+14), []),
             (.bind 1 (i+15), [result (i+16) 1 (.copy (i+15)),
               release (.reg (i+11)), exit (.copy (i+16))])] ::
           assign (i+17) (.move (i+14)) :: rest)
        next (fresh k v ((i+11, .key k) :: counts i d)) =
      .key k (fun saved => if saved then block rest next (fresh k v (keys i d k))
        else refused) := by
  subst i
  cases v <;> apply congrArg (Trace.key k) <;> funext ok <;> cases ok <;> rfl

-- Put keeps the new bytes through the lookup and places the *saved*
-- value in the pending node before asking the allocator for a box.
private def copied (k v : Bytes) (d : Nat) : Slots :=
  (26, .vec v) :: keys 3 d k

private theorem requestCopy (k v : Bytes) (d : Nat) (rest : List Step) (next : Next) :
    block (copyBytes 21 (.reg 2) :: rest) next (fresh k (some v) (keys 3 d k)) =
      .copy v (fun ok => block rest next
        (fresh k (some v) ((21, .copyResult v ok) :: keys 3 d k))) := by rfl

private theorem readCopy (k v : Bytes) (d : Nat) (ok : Bool)
    (err rest : List Step) (next : Next) :
    block (assign 22 (.move 21) ::
           branch (.move 22) [(.bind 0 23, []), (.bind 1 24, err)] ::
           assign 26 (.move 23) :: rest)
        next (fresh k (some v) ((21, .copyResult v ok) :: keys 3 d k)) =
      if ok then block rest next (fresh k (some v) (copied k v d))
      else block err (block (assign 26 (.move 23) :: rest) next)
        (fresh k (some v) ((24, .error) :: keys 3 d k)) := by cases ok <;> rfl

private theorem copyFailure (k v : Bytes) (d : Nat) (next : Next) :
    block [result 25 1 (.copy 24), release (.reg 20), release (.reg 14), exit (.copy 25)]
        next (fresh k (some v) ((24, .error) :: keys 3 d k)) = refused := by rfl

private theorem requestSaved (k v : Bytes) (d : Nat) (rest : List Step) (next : Next) :
    block (loadSaved 27 (.field 0 0) (.reg 14) :: rest) next (fresh k (some v) (copied k v d)) =
      .saved k (fun r => block rest next
        (fresh k (some v) ((27, .answer r) :: copied k v d))) := by rfl

private theorem readSaved (k v : Bytes) (d : Nat) (r : Except Unit (Option Bytes))
    (err rest : List Step) (next : Next) :
    block (assign 28 (.move 27) :: assign 29 (.move 28) ::
           branch (.move 29) [(.bind 0 30, []), (.bind 1 31, err)] ::
           assign 33 (.move 30) :: rest)
        next (fresh k (some v) ((27, .answer r) :: copied k v d)) =
      match r with
      | .ok old => block rest next (fresh k (some v) ((33, .prior old) :: copied k v d))
      | .error _ => block err (block (assign 33 (.move 30) :: rest) next)
        (fresh k (some v) ((31, .error) :: copied k v d)) := by cases r <;> rfl

private theorem savedFailure (k v : Bytes) (d : Nat) (next : Next) :
    block [result 32 1 (.copy 31), release (.reg 26), release (.reg 20), release (.reg 14),
           exit (.copy 32)] next (fresh k (some v) ((31, .error) :: copied k v d)) =
      refused := by rfl

private def pairSlots (k v : Bytes) (d : Nat) : Slots :=
  (26, .vec v) :: (14, .key k) :: counts 3 d

private theorem constructPut (k v : Bytes) (d : Nat) (old : Option Bytes)
    (rest : List Step) (next : Next) :
    block (noTail 34 :: makeNode 35 (.move 20) (.move 33) (.move 34) (.copy 8) ::
           coerce 36 (.move 35) :: rest)
        next (fresh k (some v) ((33, .prior old) :: copied k v d)) =
      block rest next (fresh k (some v) ((36, .node ⟨k, old, d⟩) :: pairSlots k v d)) := by rfl

private theorem requestPutBox (k v : Bytes) (d : Nat) (n : Node)
    (rest : List Step) (next : Next) :
    block (makeBox 37 (.move 36) :: rest)
        next (fresh k (some v) ((36, .node n) :: pairSlots k v d)) =
      .box n (fun granted => block rest next
        (fresh k (some v) ((37, .allocated n granted) :: pairSlots k v d))) := by rfl

private theorem receivePutBox (k v : Bytes) (d : Nat) (n : Node) (granted : Bool)
    (err rest : List Step) (next : Next) :
    block (branch (.move 37) [(.bind 1 39, [assign 38 (.move 39)]), (.absent, err)] ::
           assign 42 (.move 38) :: rest)
        next (fresh k (some v) ((37, .allocated n granted) :: pairSlots k v d)) =
      if granted then block rest next (fresh k (some v) ((42, .box n) :: pairSlots k v d))
      else block err (block (assign 42 (.move 38) :: rest) next)
        (fresh k (some v) (pairSlots k v d)) := by cases granted <;> rfl

private theorem putBoxFailure (k v : Bytes) (d : Nat) (next : Next) :
    block [allocError 40, result 41 1 (.copy 40), release (.reg 26), release (.reg 14),
           exit (.copy 41)] next (fresh k (some v) (pairSlots k v d)) = refused := by rfl

private def swapped (k : Bytes) (v : Option Bytes) (xs : Slots) : Frame :=
  ⟨k, v, xs, some .temporary, .live, .stay⟩

private def returned (k : Bytes) (v : Option Bytes) (xs : Slots) : Frame :=
  ⟨k, v, xs, some .original, .released, .stay⟩

private theorem lendPutMap (k v : Bytes) (d : Nat) (n : Node) (rest : List Step) (next : Next) :
    block (newMap 43 :: swapMap 44 (.field 0 0) (.move 43) :: assign 45 (.move 44) :: rest)
        next (fresh k (some v) ((42, .box n) :: pairSlots k v d)) =
      block rest next (swapped k (some v)
        ((45, .table .original) :: (42, .box n) :: pairSlots k v d)) := by rfl

private theorem requestInsert (k v : Bytes) (d : Nat) (n : Node) (rest : List Step) (next : Next) :
    block (insertInto 46 (.reg 45) (.move 14) (.move 26) :: rest) next
        (swapped k (some v) ((45, .table .original) :: (42, .box n) :: pairSlots k v d)) =
      .insert k v (fun r => block rest next
        (swapped k (some v) ((46, .answer r) :: (45, .table .original) ::
          (42, .box n) :: counts 3 d))) := by rfl

-- On either insertion result the updated original map replaces the
-- temporary map before the result is inspected.
private theorem returnPutMap (k v : Bytes) (d : Nat) (n : Node)
    (r : Except Unit (Option Bytes)) (rest : List Step) (next : Next) :
    block (assign 47 (.move 46) :: release (.field 0 0) :: write (.field 0 0) (.move 45) :: rest)
        next (swapped k (some v) ((46, .answer r) :: (45, .table .original) ::
          (42, .box n) :: counts 3 d)) =
      block rest next (returned k (some v) ((47, .answer r) :: (42, .box n) :: counts 3 d)) := by rfl

private theorem readInsert (k v : Bytes) (d : Nat) (n : Node)
    (r : Except Unit (Option Bytes)) (err rest : List Step) (next : Next) :
    block (tagOf 48 (.reg 47) :: branch (.copy 48) [(.tag 0, []), (.wild, err)] :: rest)
        next (returned k (some v) ((47, .answer r) :: (42, .box n) :: counts 3 d)) =
      match r with
      | .ok old => block rest next (returned k (some v)
        ((48, .tag 0) :: (47, .answer (.ok old)) :: (42, .box n) :: counts 3 d))
      | .error e => block err (block rest next) (returned k (some v)
        ((48, .tag 1) :: (47, .answer (.error e)) :: (42, .box n) :: counts 3 d)) := by
  cases r <;> rfl

private theorem linkPut (k v : Bytes) (d : Nat) (n : Node) (old : Option Bytes) (next : Next) :
    block [push (.reg 0) (.move 42), result 52 0 .unit, release (.reg 47), exit (.copy 52)]
        next (returned k (some v)
          ((48, .tag 0) :: (47, .answer (.ok old)) :: (42, .box n) :: counts 3 d)) =
      .done .put (.link n) := by rfl

private theorem inspectError (k v : Bytes) (d : Nat) (n : Node) (e : Unit)
    (rest : List Step) (next : Next) :
    block (checkTag (.reg 47) 1 :: fetch 49 (.payload 47 1 0) :: rest) next
        (returned k (some v)
          ((48, .tag 1) :: (47, .answer (.error e)) :: (42, .box n) :: counts 3 d)) =
      block rest next (returned k (some v)
        ((49, .error) :: (48, .tag 1) :: (47, .answer (.error e)) :: (42, .box n) :: counts 3 d)) := by rfl

private theorem discardPut (k v : Bytes) (d : Nat) (n : Node) (e : Unit) (next : Next) :
    block [result 50 1 (.copy 49), release (.reg 47), release (.reg 42), exit (.copy 50)]
        next (returned k (some v)
          ((49, .error) :: (48, .tag 1) :: (47, .answer (.error e)) :: (42, .box n) :: counts 3 d)) =
      .done .error .discard := by rfl

private theorem putControl (k v : Bytes) :
    run putBody k (some v) = expected k (some v) := by
  simp only [run, putBody, getDepth k (some v) 3 rfl, firstKey k (some v) 3 rfl,
    secondKey k (some v) 3 rfl, requestCopy, readCopy, copyFailure, requestSaved,
    readSaved, savedFailure, constructPut, requestPutBox, receivePutBox, putBoxFailure,
    lendPutMap, requestInsert, returnPutMap, readInsert, linkPut, inspectError, discardPut]
  rfl

-- A deletion prepares a node with an empty previous value. Once its
-- box is granted, it receives the option returned by remove, even on a miss.
private def oneKey (k : Bytes) (d : Nat) : Slots :=
  (13, .key k) :: counts 2 d

private theorem constructDelete (k : Bytes) (d : Nat) (rest : List Step) (next : Next) :
    block (noValue 20 :: noTail 21 :: makeNode 22 (.move 19) (.move 20) (.move 21) (.copy 7) ::
           coerce 23 (.move 22) :: rest)
        next (fresh k none (keys 2 d k)) =
      block rest next (fresh k none ((23, .node ⟨k, none, d⟩) :: oneKey k d)) := by rfl

private theorem requestDeleteBox (k : Bytes) (d : Nat) (n : Node) (rest : List Step) (next : Next) :
    block (makeBox 24 (.move 23) :: rest) next (fresh k none ((23, .node n) :: oneKey k d)) =
      .box n (fun granted => block rest next
        (fresh k none ((24, .allocated n granted) :: oneKey k d))) := by rfl

private theorem receiveDeleteBox (k : Bytes) (d : Nat) (n : Node) (granted : Bool)
    (err rest : List Step) (next : Next) :
    block (branch (.move 24) [(.bind 1 26, [assign 25 (.move 26)]), (.absent, err)] ::
           assign 29 (.move 25) :: rest)
        next (fresh k none ((24, .allocated n granted) :: oneKey k d)) =
      if granted then block rest next (fresh k none ((29, .box n) :: oneKey k d))
      else block err (block (assign 29 (.move 25) :: rest) next)
        (fresh k none (oneKey k d)) := by cases granted <;> rfl

private theorem deleteBoxFailure (k : Bytes) (d : Nat) (next : Next) :
    block [allocError 27, result 28 1 (.copy 27), release (.reg 13), exit (.copy 28)]
        next (fresh k none (oneKey k d)) = refused := by rfl

private theorem lendDeleteMap (k : Bytes) (d : Nat) (n : Node) (rest : List Step) (next : Next) :
    block (newMap 30 :: swapMap 31 (.field 0 0) (.move 30) :: assign 32 (.move 31) :: rest)
        next (fresh k none ((29, .box n) :: oneKey k d)) =
      block rest next (swapped k none
        ((32, .table .original) :: (29, .box n) :: oneKey k d)) := by rfl

private theorem requestRemove (k : Bytes) (d : Nat) (n : Node) (rest : List Step) (next : Next) :
    block (removeFrom 33 (.reg 32) (.reg 13) :: rest) next
        (swapped k none ((32, .table .original) :: (29, .box n) :: oneKey k d)) =
      .remove k (fun old => block rest next
        (swapped k none ((33, .prior old) :: (32, .table .original) :: (29, .box n) :: oneKey k d))) := by rfl

private theorem returnDeleteMap (k : Bytes) (d : Nat) (n : Node) (old : Option Bytes)
    (rest : List Step) (next : Next) :
    block (assign 34 (.move 33) :: release (.field 0 0) :: write (.field 0 0) (.move 32) :: rest)
        next (swapped k none
          ((33, .prior old) :: (32, .table .original) :: (29, .box n) :: oneKey k d)) =
      block rest next (returned k none ((34, .prior old) :: (29, .box n) :: oneKey k d)) := by rfl

private def flags (old : Option Bytes) (hit : Bool) : Slots :=
  [(37, .flag hit), (35, .flag hit), (36, .tag (if old.isSome then 1 else 0))]

private theorem readRemove (k : Bytes) (d : Nat) (n : Node) (old : Option Bytes) (miss : Bool)
    (rest : List Step) (next : Next) :
    block (tagOf 36 (.reg 34) ::
           branch (.copy 36) [(.tag 1, [assign 35 (.flag true)]), (.wild, [assign 35 (.flag miss)])] ::
           assign 37 (.copy 35) :: rest)
        next (returned k none ((34, .prior old) :: (29, .box n) :: oneKey k d)) =
      block rest next (returned k none (flags old (if old.isSome then true else miss) ++
        (34, .prior old) :: (29, .box n) :: oneKey k d)) := by cases old <;> rfl

private theorem movePrevious (k : Bytes) (d : Nat) (old : Option Bytes) (hit : Bool)
    (rest : List Step) (next : Next) :
    block (release (.boxed 29 1) :: write (.boxed 29 1) (.move 34) :: rest)
        next (returned k none (flags old hit ++
          (34, .prior old) :: (29, .box ⟨k, none, d⟩) :: oneKey k d)) =
      block rest next (returned k none
        ((29, .box ⟨k, old, d⟩) :: (flags old hit ++ oneKey k d))) := by rfl

private theorem linkDelete (k : Bytes) (d : Nat) (old : Option Bytes) (hit : Bool) (next : Next) :
    block [push (.reg 0) (.move 29), result 39 0 (.copy 37), release (.reg 13), exit (.copy 39)]
        next (returned k none ((29, .box ⟨k, old, d⟩) :: (flags old hit ++ oneKey k d))) =
      .done (if hit then .yes else .no) (.link ⟨k, old, d⟩) := by rfl

private theorem missFalse (old : Option Bytes) :
    (if old.isSome then true else false) = old.isSome := by cases old <;> rfl

private theorem deleteControl (k : Bytes) :
    run deleteBody k none = expected k none := by
  simp only [run, deleteBody, getDepth k none 2 rfl, firstKey k none 2 rfl,
    secondKey k none 2 rfl, constructDelete, requestDeleteBox, receiveDeleteBox,
    deleteBoxFailure, lendDeleteMap, requestRemove, returnDeleteMap, readRemove,
    movePrevious, linkDelete, missFalse]
  rfl

/-- For arbitrary depth, allocation and table replies, the projected
calls and every continuation agree with the specified control tree. -/
theorem control (k : Bytes) (v : Option Bytes) : start k v = expected k v := by
  cases v with
  | none => exact deleteControl k
  | some v => exact putControl k v

-- These are independent projections of six changed Core bodies. Supply
-- replies only when the matching effect is reached. An unexpected call
-- gives none, which is distinct from an observed interpreter fault.
@edits@

private inductive Answer where
  | depth (d : Nat)
  | key
  | copy
  | saved (old : Option Bytes)
  | grant
  | denyInsert
  | remove (old : Option Bytes)

private def drive : List Answer → Trace → Option Trace
  | [], t => some t
  | .depth d :: rest, .depth next => drive rest (next (some d))
  | .key :: rest, .key _ next => drive rest (next true)
  | .copy :: rest, .copy _ next => drive rest (next true)
  | .saved old :: rest, .saved _ next => drive rest (next (.ok old))
  | .grant :: rest, .box _ next => drive rest (next true)
  | .denyInsert :: rest, .insert _ _ next => drive rest (next (.error ()))
  | .remove old :: rest, .remove _ next => drive rest (next old)
  | _, _ => none

-- After the first conversion the changed second conversion reads the
-- value slice. This distinguishes the two operands whenever k ≠ v.
theorem wrongKey (k v : Bytes) (d : Nat) :
    ∃ resume, drive [.depth d, .key] (run putWrongKey k (some v)) =
      some (.key v resume) := by
  simp only [run, putWrongKey, getDepth k (some v) 3 rfl, firstKey k (some v) 3 rfl,
    drive, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem maskedFailure (k v : Bytes) (d : Nat) (old : Option Bytes) :
    drive [.depth d, .key, .key, .copy, .saved old, .grant, .denyInsert]
      (run putMaskInsert k (some v)) = some (.done .put .discard) := by
  simp only [run, putMaskInsert, getDepth k (some v) 3 rfl, firstKey k (some v) 3 rfl,
    secondKey k (some v) 3 rfl, requestCopy, readCopy, requestSaved, readSaved,
    constructPut, requestPutBox, receivePutBox, lendPutMap, requestInsert, returnPutMap,
    readInsert, inspectError, drive, ↓reduceIte]
  rfl

theorem missingBoxDrop (k v : Bytes) (d : Nat) (old : Option Bytes) :
    drive [.depth d, .key, .key, .copy, .saved old, .grant, .denyInsert]
      (run putLeakBox k (some v)) = some .fault := by
  simp only [run, putLeakBox, getDepth k (some v) 3 rfl, firstKey k (some v) 3 rfl,
    secondKey k (some v) 3 rfl, requestCopy, readCopy, requestSaved, readSaved,
    constructPut, requestPutBox, receivePutBox, lendPutMap, requestInsert, returnPutMap,
    readInsert, inspectError, drive, ↓reduceIte]
  rfl

theorem forbiddenKeyCopy (k v : Bytes) (d : Nat) (old : Option Bytes) :
    drive [.depth d, .key, .key, .copy, .saved old, .grant]
      (run putCopyOwner k (some v)) = some .fault := by
  simp only [run, putCopyOwner, getDepth k (some v) 3 rfl, firstKey k (some v) 3 rfl,
    secondKey k (some v) 3 rfl, requestCopy, readCopy, requestSaved, readSaved,
    constructPut, requestPutBox, receivePutBox, lendPutMap, drive, ↓reduceIte]
  rfl

theorem falseHit (k : Bytes) (d : Nat) :
    drive [.depth d, .key, .key, .grant, .remove none] (run deleteMiss k none) =
      some (.done .yes (.link ⟨k, none, d⟩)) := by
  simp only [run, deleteMiss, getDepth k none 2 rfl, firstKey k none 2 rfl,
    secondKey k none 2 rfl, constructDelete, requestDeleteBox, receiveDeleteBox,
    lendDeleteMap, requestRemove, returnDeleteMap, readRemove, movePrevious, linkDelete,
    drive, ↓reduceIte]
  rfl

theorem missingKeyDrop (k : Bytes) (d : Nat) (old : Option Bytes) :
    drive [.depth d, .key, .key, .grant, .remove old] (run deleteLeakKey k none) =
      some .fault := by
  simp only [run, deleteLeakKey, getDepth k none 2 rfl, firstKey k none 2 rfl,
    secondKey k none 2 rfl, constructDelete, requestDeleteBox, receiveDeleteBox,
    lendDeleteMap, requestRemove, returnDeleteMap, readRemove, movePrevious,
    drive, ↓reduceIte]
  rfl

run_cmd do
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``wrongKey
  checkNativeProofAxioms ``maskedFailure
  checkNativeProofAxioms ``missingBoxDrop
  checkNativeProofAxioms ``forbiddenKeyCopy
  checkNativeProofAxioms ``falseHit
  checkNativeProofAxioms ``missingKeyDrop

end NativeProof.EditCore
