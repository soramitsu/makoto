import RestoreCopy

/-!
Interpret the copy loop and its push helper from executable Core. The
allocation primitive uses the existing 64-bit reserve plan. Each load
requires the checked index of the same slice. A fault is distinct from
a normal error return with a discarded output vector.
-/
namespace NativeProof.ByteLoop
open GetAllocation (Bytes)
open RestoreCopy (Buffer)

inductive Operand where
  | move (i : Nat)
  | copy (i : Nat)
  | lit (n : Nat)
  | unit

inductive Value where
  | vec (xs : Bytes) (cap : Nat)
  | num (n : Nat)
  | flag (b : Bool)
  | token (src i : Nat)
  | byte (v : Int)
  | unit
  | error
  | status (ok : Bool)
  | result (v : Option Bytes)

def copyable : Value → Bool
  | .vec .. | .result _ => false
  | _ => true

abbrev Slots := List (Nat × Value)

structure Frame where
  src : Bytes
  failAt : Nat
  calls : List Nat
  slots : Slots

inductive Exit where
  | fault
  | pushed (ok : Bool) (buf : Buffer)
  | done (v : Option Bytes) (calls : List Nat)

abbrev Next := Frame → Exit
abbrev Step := Next → Next

def checked (next : Next) : Option Frame → Exit
  | none => .fault
  | some s => next s

def block : List Step → Step
  | [], next => next
  | step :: rest, next => step (block rest next)

def put (s : Frame) (i : Nat) (x : Value) : Option Frame := do
  if (s.slots.lookup i).isSome then failure
  return { s with slots := (i, x) :: s.slots }

def replace (s : Frame) (i : Nat) (x : Value) : Frame :=
  { s with slots := s.slots.map fun p => if p.1 = i then (i, x) else p }

def erase (i : Nat) : Slots → Slots
  | [] => []
  | (j, v) :: rest => if i = j then rest else (j, v) :: erase i rest

def read (s : Frame) : Operand → Option (Value × Frame)
  | .lit n => some (.num n, s)
  | .unit => some (.unit, s)
  | .move i => do
    let x ← s.slots.lookup i
    return (x, { s with slots := erase i s.slots })
  | .copy i => do
    let x ← s.slots.lookup i
    if copyable x then return (x, s) else failure

def assign (i : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  put s i x

def update (i : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.num x, s) ← read s op | failure
  let .num _ ← s.slots.lookup i | failure
  return replace s i (.num x)

def release (i : Nat) : Step := fun next s => checked next do
  let (.vec .., s) ← read s (.move i) | failure
  return s

def allocError (i : Nat) : Step := fun next s => checked next (put s i .error)

def unitResult (i tag : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match tag, x with
  | 0, .unit => put s i (.status true)
  | 1, .error => put s i (.status false)
  | _, _ => failure

def vecResult (i tag : Nat) (op : Operand) : Step := fun next s => checked next do
  let (x, s) ← read s op
  match tag, x with
  | 0, .vec xs _ => put s i (.result (some xs))
  | 1, .error => put s i (.result none)
  | _, _ => failure

def exit (op : Operand) : Step := fun _ s =>
  match read s op with
  | some (.status ok, s) =>
    match s.slots.lookup 0 with
    | some (.vec xs cap) => .pushed ok ⟨xs, cap, s.calls⟩
    | _ => .fault
  | some (.result xs, s) =>
    if s.slots.all (fun p => copyable p.2) then .done xs s.calls else .fault
  | _ => .fault

def negate (i : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.flag b, s) ← read s op | failure
  put s i (.flag (!b))

def branch (op : Operand) (yes no : List Step) : Step := fun next s =>
  match read s op with
  | some (.flag b, rest) => block (if b then yes else no) next rest
  | _ => .fault

def dispatch (ok : Bool) (next : Next) (s : Frame) : List (Nat × Nat × List Step) → Exit
  | [] => .fault
  | (tag, dst, steps) :: rest =>
    if tag = (if ok then 0 else 1)
    then checked (block steps next) (put s dst (if ok then .unit else .error))
    else dispatch ok next s rest

def choose (op : Operand) (cases : List (Nat × Nat × List Step)) : Step := fun next s =>
  match read s op with
  | some (.status ok, rest) => dispatch ok next rest cases
  | _ => .fault

-- Both fit and rejection before an allocation leave the log untouched.
-- A denied request changes the log but preserves the input vector.
def request (n f : Nat) (b : Buffer) : Bool × Buffer :=
  match WideReserve.interpPlan b.bytes.length b.cap n 1 with
  | .fits => (true, b)
  | .refuse => (false, b)
  | .request cap =>
    let calls := b.calls ++ [cap]
    if f = b.calls.length + 1 then (false, { b with calls })
    else (true, { b with calls, cap })

def setBuffer (s : Frame) (i : Nat) (b : Buffer) :=
  replace { s with calls := b.calls } i (.vec b.bytes b.cap)

def reserve (dst target : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.num n, s) ← read s op | failure
  let .vec xs cap ← s.slots.lookup target | failure
  let (ok, b) := request n s.failAt ⟨xs, cap, s.calls⟩
  put (setBuffer s target b) dst (.flag ok)

def appendByte (target : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.byte x, s) ← read s op | failure
  let .vec xs cap ← s.slots.lookup target | failure
  if xs.length < cap then return replace s target (.vec (xs ++ [x]) cap)
  else failure

def pushBody : List Step :=
  @push@

def push (code : List Step) (f : Nat) (b : Buffer) (x : Int) : Exit :=
  block code (fun _ => .fault)
    ⟨[], f, b.calls, [(1, .byte x), (0, .vec b.bytes b.cap)]⟩

def invoke (code : List Step) (dst target : Nat) (op : Operand) : Step := fun next s => checked next do
  let (.byte x, s) ← read s op | failure
  let .vec xs cap ← s.slots.lookup target | failure
  let .pushed ok b := push code s.failAt ⟨xs, cap, s.calls⟩ x | failure
  put (setBuffer s target b) dst (.status ok)

def newVec (i : Nat) : Step := fun next s => checked next (put s i (.vec [] 0))

def lengthOf (i src : Nat) : Step := fun next s => checked next do
  if src = 0 ∧ s.src.length < 2 ^ 64 then put s i (.num s.src.length) else failure

def less (i : Nat) (lhs rhs : Operand) : Step := fun next s => checked next do
  let (.num a, s) ← read s lhs | failure
  let (.num b, s) ← read s rhs | failure
  put s i (.flag (decide (a < b)))

def add (i : Nat) (lhs rhs : Operand) : Step := fun next s => checked next do
  let (.num a, s) ← read s lhs | failure
  let (.num b, s) ← read s rhs | failure
  let sum ← ByteReserve.checkedAdd a b
  put s i (.num sum)

def bounds (dst src : Nat) (index : Operand) : Step := fun next s => checked next do
  let (.num i, s) ← read s index | failure
  if src = 0 ∧ i < s.src.length then put s dst (.token src i) else failure

def load (dst src checkedIndex : Nat) : Step := fun next s => checked next do
  let .token base i ← s.slots.lookup checkedIndex | failure
  if base ≠ src ∨ src ≠ 0 then failure
  let x ← s.src[i]?
  put s dst (.byte x)

structure Program where
  setup : List Step
  head : List Step
  cond : Operand
  firstLocal : Nat
  body : List Step
  finish : List Step

def program (helper : List Step) : Program :=
  @loop@

-- Keep the function locals across the back edge. The loop cannot
-- abandon owned values in its temporary registers.
def again (first : Nat) (next : Next) : Next := fun s =>
  if s.slots.all (fun p => decide (p.1 < first) || copyable p.2)
  then next { s with slots := s.slots.filter fun p => decide (p.1 < first) }
  else .fault

def round (p : Program) (next : Next) : Next :=
  block p.head fun s =>
    match read s p.cond with
    | some (.flag true, rest) => block p.body (again p.firstLocal next) rest
    | some (.flag false, rest) => block p.finish (fun _ => .fault) rest
    | _ => .fault

def loop (p : Program) : Nat → Next
  | 0 => fun _ => .fault
  | fuel+1 => round p (loop p fuel)

def observe : Exit → Option (Option Bytes × List Nat)
  | .done v calls => some (v, calls)
  | _ => none

def run (p : Program) (v : Bytes) (f : Nat) : Option (Option Bytes × List Nat) :=
  observe (block p.setup (loop p (v.length + 1)) ⟨v, f, [], []⟩)

def start (v : Bytes) (f : Nat) := run (program pushBody) v f

private def reserved (f : Nat) (b : Buffer) (x : Int) (ok : Bool) : Frame :=
  ⟨[], f, b.calls, [(2, .flag ok), (1, .byte x), (0, .vec b.bytes b.cap)]⟩

private def passed (f : Nat) (b : Buffer) (x : Int) : Frame :=
  ⟨[], f, b.calls, [(4, .flag false), (3, .flag true), (2, .flag true),
    (1, .byte x), (0, .vec b.bytes b.cap)]⟩

private theorem firstRequest (f : Nat) (b : Buffer) (x : Int) (rest : List Step) :
    push (reserve 2 0 (.lit 1) :: rest) f b x =
      block rest (fun _ => .fault)
        (reserved f (request 1 f b).2 x (request 1 f b).1) := by rfl

private theorem branchResult (f : Nat) (b : Buffer) (x : Int) (ok : Bool)
    (rest : List Step) (next : Next) :
    block (assign 3 (.copy 2) :: negate 4 (.copy 3) ::
      branch (.copy 4) [allocError 5, unitResult 6 1 (.copy 5), exit (.copy 6)] [] :: rest)
        next (reserved f b x ok) =
      if ok then block rest next (passed f b x) else .pushed false b := by
  cases ok <;> rfl

private theorem appended (f : Nat) (b : Buffer) (x : Int) (next : Next)
    (room : b.bytes.length < b.cap) :
    block [appendByte 0 (.copy 1), unitResult 7 0 .unit, exit (.copy 7)]
        next (passed f b x) =
      .pushed true { b with bytes := b.bytes ++ [x] } := by
  simp [block, appendByte, read, passed, List.lookup, copyable, room]
  rfl

private theorem spare (b : Buffer) (f : Nat) (ok : (request 1 f b).1 = true) :
    (request 1 f b).2.bytes.length < (request 1 f b).2.cap := by
  by_cases h : b.bytes.length + 1 < 2 ^ 64
  · by_cases fits : b.bytes.length + 1 ≤ b.cap
    · simp [request, WideReserve.interpPlan, ByteReserve.checkedAdd, h, fits]
      exact fits
    · by_cases grow : b.bytes.length + 1 ≤ WideReserve.slots 1
      · by_cases denied : f = b.calls.length + 1
        · simp [request, WideReserve.interpPlan, ByteReserve.checkedAdd, h, fits, grow, denied] at ok
        · simp [request, WideReserve.interpPlan, ByteReserve.checkedAdd, h, fits, grow, denied]
          split <;> omega
      · simp [request, WideReserve.interpPlan, ByteReserve.checkedAdd, h, fits, grow] at ok
  · simp [request, WideReserve.interpPlan, ByteReserve.checkedAdd, h] at ok

def outcome (b : Buffer) : Except (List Nat) Buffer → Exit
  | .ok next => .pushed true next
  | .error log => .pushed false { b with calls := log }

/-- Executing the reserve, refusal branch and guarded append agrees
with the single-step model for every buffer and denial index. -/
theorem pushControl (f : Nat) (b : Buffer) (x : Int) :
    push pushBody f b x = outcome b (RestoreCopy.push f b x) := by
  rw [pushBody, firstRequest, branchResult]
  by_cases ok : (request 1 f b).1 = true
  · rw [if_pos ok, appended _ _ _ _ (spare b f ok)]
    unfold request at ok
    unfold request RestoreCopy.push
    cases plan : WideReserve.interpPlan b.bytes.length b.cap 1 1 with
    | fits => rfl
    | refuse => simp [plan] at ok
    | request n =>
      by_cases d : f = b.calls.length + 1
      · simp [plan, d] at ok
      · simp [d, outcome]
  · rw [if_neg ok]
    unfold request at ok
    unfold request RestoreCopy.push
    cases plan : WideReserve.interpPlan b.bytes.length b.cap 1 1 with
    | fits => simp [plan] at ok
    | refuse => rfl
    | request n =>
      by_cases d : f = b.calls.length + 1
      · simp [d, outcome]
      · simp [plan, d] at ok

-- At the head of each trip the loop has one live vector and the
-- original length. Register 6 is the only carried scalar that changes.
private def locals (v : Bytes) (i : Nat) (b : Buffer) : Slots :=
  [(6, .num i), (5, .num v.length), (4, .num v.length), (3, .num 0), (2, .vec b.bytes b.cap)]

private def atHead (v : Bytes) (f i : Nat) (b : Buffer) : Frame :=
  ⟨v, f, b.calls, locals v i b⟩

private def atTest (v : Bytes) (f i : Nat) (b : Buffer) (test : Bool) : Frame :=
  ⟨v, f, b.calls, (7, .flag test) :: locals v i b⟩

private def indexed (v : Bytes) (i : Nat) (b : Buffer) : Slots :=
  (9, .num (i+1)) :: (8, .num i) :: (7, .flag true) :: locals v (i+1) b

private def loaded (v : Bytes) (i : Nat) (b : Buffer) (x : Int) : Slots :=
  (13, .byte x) :: (12, .token 0 i) :: indexed v i b

private theorem setup (v : Bytes) (f : Nat) (next : Next) (bound : v.length < 2 ^ 64) :
    block (program pushBody).setup next ⟨v, f, [], []⟩ =
      next (atHead v f 0 ⟨[], 0, []⟩) := by
  change block [lengthOf 4 0, assign 5 (.copy 4), assign 6 (.copy 3)]
    next ⟨v, f, [], [(3, .num 0), (2, .vec [] 0)]⟩ = _
  simp [block, lengthOf, bound]
  rfl

private theorem test (v : Bytes) (f i : Nat) (b : Buffer) (next : Next) :
    block (program pushBody).head next (atHead v f i b) =
      next (atTest v f i b (decide (i < v.length))) := by rfl

private theorem finished (v : Bytes) (f i : Nat) (b : Buffer) (next : Next)
    (stop : ¬ i < v.length) :
    round (program pushBody) next (atHead v f i b) = .done (some b.bytes) b.calls := by
  rw [round, test, decide_eq_false stop]
  rfl

private theorem entered (v : Bytes) (f i : Nat) (b : Buffer) (next : Next)
    (go : i < v.length) :
    round (program pushBody) next (atHead v f i b) =
      block (program pushBody).body (again 7 next) (atTest v f i b true) := by
  rw [round, test, decide_eq_true go]
  rfl

-- Copy the old index before incrementing it. A legal trip is enough
-- to prove the actual Usize addition cannot overflow.
private theorem indexStep (v : Bytes) (f i : Nat) (b : Buffer) (rest : List Step) (next : Next)
    (go : i < v.length) (bound : v.length < 2 ^ 64) :
    block (assign 8 (.copy 6) :: add 9 (.copy 6) (.lit 1) :: update 6 (.copy 9) :: rest)
        next (atTest v f i b true) = block rest next ⟨v, f, b.calls, indexed v i b⟩ := by
  have safe : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt go bound
  simp [block, assign, add, atTest, locals, read, copyable, List.lookup, put, checked,
    ByteReserve.checkedAdd, safe]
  rfl

private theorem checkedLoad (v : Bytes) (f i : Nat) (b : Buffer) (x : Int)
    (rest : List Step) (next : Next) (go : i < v.length) (actual : v[i]? = some x) :
    block (bounds 12 0 (.copy 8) :: load 13 0 12 :: rest) next
        ⟨v, f, b.calls, indexed v i b⟩ =
      block rest next ⟨v, f, b.calls, loaded v i b x⟩ := by
  have same : v[i] = x := by simpa [go] using actual
  simp [block, bounds, indexed, locals, read, copyable, List.lookup, put, checked, go, load, same]
  rfl

private def returned (v : Bytes) (f i : Nat) (b : Buffer) (x : Int) (ok : Bool) : Frame :=
  ⟨v, f, b.calls, (14, .status ok) :: loaded v i b x⟩

private theorem callPush (v : Bytes) (f i : Nat) (b : Buffer) (x : Int)
    (rest : List Step) (next : Next) :
    block (invoke pushBody 14 2 (.copy 13) :: rest)
        next ⟨v, f, b.calls, loaded v i b x⟩ =
      match RestoreCopy.push f b x with
      | .ok out => block rest next (returned v f i out x true)
      | .error calls => block rest next (returned v f i { b with calls } x false) := by
  simp [block, invoke, loaded, indexed, locals, read, copyable, List.lookup, pushControl]
  cases RestoreCopy.push f b x <;> rfl

private theorem testPush (v : Bytes) (f i : Nat) (b : Buffer) (x : Int) (ok : Bool) (next : Next) :
    block [assign 15 (.copy 14), choose (.copy 15)
      [(0, 16, []), (1, 17, [vecResult 18 1 (.copy 17), release 2, exit (.move 18)])]]
      (again 7 next) (returned v f i b x ok) =
      if ok then next (atHead v f (i+1) b) else .done none b.calls := by
  cases ok <;> rfl

-- Once push reports an error, the return is independent of next.
-- In particular, the rest of the slice cannot issue another request.
theorem trip (v : Bytes) (f i : Nat) (b : Buffer) (x : Int) (next : Next)
    (go : i < v.length) (bound : v.length < 2 ^ 64) (actual : v[i]? = some x) :
    round (program pushBody) next (atHead v f i b) =
      match RestoreCopy.push f b x with
      | .ok out => next (atHead v f (i+1) out)
      | .error calls => .done none calls := by
  rw [entered _ _ _ _ _ go]
  simp only [program]
  rw [indexStep _ _ _ _ _ _ go bound, checkedLoad _ _ _ _ _ _ _ go actual, callPush]
  cases RestoreCopy.push f b x <;> simp only [testPush, Bool.false_eq_true, if_false, if_true]

private def finish : Except (List Nat) Buffer → Exit
  | .ok b => .done (some b.bytes) b.calls
  | .error calls => .done none calls

-- Fuel includes the final false guard. It does not impose a limit on
-- the input beyond the machine-word length of a representable slice.
private theorem suffix (v : Bytes) (f : Nat) (bound : v.length < 2 ^ 64)
    (rest : Bytes) (i : Nat) (b : Buffer) (length : i + rest.length = v.length)
    (bytes : v.drop i = rest) :
    loop (program pushBody) (rest.length + 1) (atHead v f i b) =
      finish (rest.foldlM (RestoreCopy.push f) b) := by
  induction rest generalizing i b with
  | nil =>
    have stop : ¬ i < v.length := by simp at length; omega
    rw [loop, finished _ _ _ _ _ stop]
    rfl
  | cons x xs ih =>
    simp only [List.length_cons] at length ⊢
    have go : i < v.length := by omega
    have actual : v[i]? = some x := by simpa using congrArg List.head? bytes
    have tail : v.drop (i+1) = xs := by rw [← List.drop_drop, bytes]; rfl
    rw [loop, trip _ _ _ _ _ _ go bound actual]
    cases h : RestoreCopy.push f b x with
    | error calls => simp [List.foldlM_cons, h, Bind.bind, Except.bind, finish]
    | ok out =>
      simpa [List.foldlM_cons, h, Bind.bind, Except.bind] using ih (i+1) out (by omega) tail

/-- The copied bytes or refusal, including the entire ordered request
log, match the existing copy model for every representable length. -/
theorem control (v : Bytes) (f : Nat) (bound : v.length < 2 ^ 64) :
    start v f = some (RestoreCopy.copy v f) := by
  rw [start, run, setup _ _ _ bound, suffix v f bound v 0 _ (Nat.zero_add _) List.drop_zero]
  unfold RestoreCopy.copy
  cases v.foldlM (RestoreCopy.push f) ⟨[], 0, []⟩ <;> rfl

-- These controls change executable operands, branch tests and ownership.
-- A fault (none) differs from a handled denial (some (none, requests)).
@edits@

theorem examples :
    start [7] 0 = some (some [7], [1]) ∧
    start [7] 1 = some (none, [1]) ∧
    start [7, 8, 9] 2 = some (none, [1, 2]) := by
  rw [control _ _ (by decide), control _ _ (by decide), control _ _ (by decide),
    RestoreCopy.failedSecond.2]
  decide

theorem changed :
    run extra [7] 0 = some (some [7], [2]) ∧
    run unchecked [7] 1 = none ∧
    run reversed [7] 0 = some (some [], []) ∧
    run stalled [7] 0 = none ∧
    run advanced [7] 0 = none ∧
    run leaked [7] 1 = none ∧
    run copied [7] 0 = none := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``pushControl
  checkNativeProofAxioms ``trip
  checkNativeProofAxioms ``control
  checkNativeProofAxioms ``examples
  checkNativeProofAxioms ``changed

end NativeProof.ByteLoop
