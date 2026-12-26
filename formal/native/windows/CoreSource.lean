/- Executable semantics for the admitted Core fragment used by the Windows
   byte-stream and workspace packages. Only normal execution is in scope.
   A missing operand, checked fault or exhausted bound produces no result. -/
import Entries

namespace Windows.Source

inductive Atom where
  | lit (n : Nat)
  | copy (localId : Nat)

inductive Op where
  | eq | add8 | addWrap8 | subWrap8 | sub | and8 | or8 | xor8

inductive Rhs where
  | use (v : Atom)
  | binary (op : Op) (left right : Atom)
  | cast8 (v : Atom)
  | load (buffer index : Nat)

inductive Arg where
  | scratch (size : Nat)
  | mut (buffer : Nat)
  | value (v : Atom)

inductive Stmt where
  | bind (dst : Nat) (rhs : Rhs)
  | check (dst buffer : Nat) (index : Atom)
  | store (buffer index : Nat) (v : Atom)
  | read (dst : Nat)
  | call (dst callee : Nat) (args : List Arg)
  | branch (cond : Atom) (yes no : List Stmt)
  | switch (arg : Atom) (binder : Nat) (present absent : List Stmt)
  | ret (value : Atom)

structure Fn where
  localCount : Nat
  body : List Stmt

structure Program where
  functions : List (Option Fn)
  entry : Nat

inductive Value where
  | num (n : Nat)
  | flag (b : Bool)
  | buffer (id : Nat)
  | byte (result : Option (Fin 256))

abbrev Frame := List (Option Value)
abbrev Heap := List (List Nat)

structure World where
  input : List (Fin 256)
  heap : Heap
  reads : Nat

private def get (f : Frame) (i : Nat) : Option Value := f[i]?.join

private def put (f : Frame) (i : Nat) (v : Value) : Option Frame := do
  guard (i < f.length)
  return f.set i (some v)

private def operand (f : Frame) : Atom → Option Value
  | .lit n => some (.num n)
  | .copy i => get f i

private def number (f : Frame) (a : Atom) : Option Nat := do
  let .num n ← operand f a | none
  return n

private def address (f : Frame) (heap : Heap) (buf : Nat) (a : Atom) :
    Option (Nat × List Nat × Nat) := do
  let .buffer id ← get f buf | none
  let bytes ← heap[id]?
  let index ← number f a
  guard (index < bytes.length)
  return (id, bytes, index)

private def checkedByte (n : Nat) : Option Value :=
  if n < 256 then some (.num n) else none

private def rhs (f : Frame) (heap : Heap) : Rhs → Option Value
  | .use v => operand f v
  | .cast8 v => do checkedByte (← number f v)
  | .load buf idx => do
    let (_, bytes, i) ← address f heap buf (.copy idx)
    return .num (← bytes[i]?)
  | .binary op a b => do
    let x ← number f a
    let y ← number f b
    match op with
    | .eq => return .flag (x == y)
    | .add8 => checkedByte (x + y)
    | .addWrap8 => return .num ((x + y) % 256)
    | .subWrap8 => return .num ((x + 256 - y) % 256)
    | .sub => guard (y ≤ x) *> pure (.num (x - y))
    | .and8 => checkedByte (x &&& y)
    | .or8 => checkedByte (x ||| y)
    | .xor8 => checkedByte (x ^^^ y)

-- Parameters occupy consecutive initial locals in this fragment. Fresh
-- scratch arguments get distinct identities. Reborrowing shares the caller's
-- buffer, so writes made by recursive calls are visible on return.
private def argument (f : Frame) (heap : Heap) : Arg → Option (Value × Heap)
  | .scratch n => some (.buffer heap.length, heap ++ [List.replicate n 0])
  | .mut i => do
    let .buffer id ← get f i | none
    return (.buffer id, heap)
  | .value a => do return (← operand f a, heap)

private def arguments (f : Frame) (heap : Heap) : List Arg → Option (Frame × Heap)
  | [] => some ([], heap)
  | arg :: rest => do
    let (v, heap) ← argument f heap arg
    let (tail, heap) ← arguments f heap rest
    return (some v :: tail, heap)

-- The bound is a recursion depth limit. Both a call and its continuation
-- must succeed within the smaller bound. Only the return value and changes
-- to the caller's buffers and input stream survive the call.
def execute (p : Program) : Nat → List Stmt → Frame → World → Option (Nat × World)
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | fuel+1, s :: rest, f, w => do
    match s with
    | .ret a => return (← number f a, w)
    | .bind dst r =>
      execute p fuel rest (← put f dst (← rhs f w.heap r)) w
    | .check dst buf index =>
      let (_, _, i) ← address f w.heap buf index
      execute p fuel rest (← put f dst (.num i)) w
    | .store buf index a =>
      let (id, bytes, i) ← address f w.heap buf (.copy index)
      let value ← number f a
      execute p fuel rest f {w with heap := w.heap.set id (bytes.set i value)}
    | .read dst =>
      let next ← put f dst (.byte w.input.head?)
      execute p fuel rest next {w with input := w.input.tail, reads := w.reads + 1}
    | .branch cond yes no =>
      let .flag b ← operand f cond | none
      execute p fuel ((if b then yes else no) ++ rest) f w
    | .switch a binder present absent =>
      let .byte b ← operand f a | none
      match b with
      | none => execute p fuel (absent ++ rest) f w
      | some n => execute p fuel (present ++ rest) (← put f binder (.num n.val)) w
    | .call dst callee args =>
      let fn ← p.functions[callee]?.join
      let (params, heap) ← arguments f w.heap args
      guard (params.length ≤ fn.localCount)
      let frame := params ++ List.replicate (fn.localCount - params.length) none
      let (result, after) ← execute p fuel fn.body frame {w with heap}
      execute p fuel rest (← put f dst (.num result)) {after with heap := after.heap.take w.heap.length}

def evaluate (p : Program) (input : List (Fin 256)) (fuel := 128) : Option (Nat × World) := do
  let fn ← p.functions[p.entry]?.join
  execute p fuel fn.body (List.replicate fn.localCount none) ⟨input, [], 0⟩

-- A return from a branch skips the outer continuation, including its reads.
example : evaluate ⟨[some ⟨2, [.bind 0 (.binary .eq (.lit 0) (.lit 0)),
    .branch (.copy 0) [.ret (.lit 7)] [], .read 1, .ret (.lit 8)]⟩], 0⟩ [] =
    some (7, ⟨[], [], 0⟩) := by rfl

-- Explicit EOF counts as one event. An exhausted tape blocks ReadFile.
-- The PE must complete on precisely the Core event prefix, and it must
-- not complete with *any* observation on a shorter tape.
structure ExactPrefix (file : Option Image) (cfg : Scenario) (reads : Nat)
    (goal : Observation) : Prop where
  full : Checks file cfg goal
  available : reads ≤ cfg.input.length
  sufficient : Checks file {cfg with input := cfg.input.take reads} goal
  necessary : ∀ k, k < reads → ∀ obs, ¬Checks file {cfg with input := cfg.input.take k} obs

private theorem same_result {file : Option Image} {cfg : Scenario} {a b : Observation}
    (first : Checks file cfg a) (second : Checks file cfg b) : a = b := by
  obtain ⟨p, rfl, h, _⟩ := first
  obtain ⟨q, eq, k, _⟩ := second
  cases eq
  exact unique h k

theorem ExactPrefix.empty {file : Option Image} {goal : Observation}
    (tail : List Input) (done : Checks file {} goal) :
    ExactPrefix file {input := tail} 0 goal :=
  ⟨done.append tail, Nat.zero_le _, done, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

-- A different result on changing just the last event witnesses necessity.
-- A shorter successful execution would extend to both tapes unchanged.
theorem ExactPrefix.last {file : Option Image} {goal other : Observation}
    (prior : List Input) (event changed : Input) (tail : List Input)
    (done : Checks file {input := prior ++ [event]} goal)
    (alternate : Checks file {input := prior ++ [changed]} other)
    (different : goal ≠ other) :
    ExactPrefix file {input := prior ++ event :: tail} (prior.length + 1) goal := by
  constructor
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using done.append tail
  · simp
  · simpa [List.take_append, List.take_of_length_le (Nat.le_succ prior.length)] using done
  · intro k hk obs early
    change Checks file {input := (prior ++ event :: tail).take k} obs at early
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ hk)] at early
    have short := early.append (prior.drop k)
    simp only [List.take_append_drop] at short
    exact different ((same_result done (short.append [event])).trans
      (same_result (short.append [changed]) alternate))

-- This fragment has no output operation. Require a completed computation,
-- the exact number of reads, the unread suffix and no outstanding scratch.
def Agrees (p : Program) (file : Option Image) (input : List (Fin 256))
    (cfg : Scenario) (reads : Nat) : Prop :=
  ∃ status, evaluate p input = some (status, ⟨input.drop reads, [], reads⟩) ∧
    ExactPrefix file cfg reads ⟨[], status, [], []⟩

end Windows.Source
