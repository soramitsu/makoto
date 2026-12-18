import LocalCImages

/-!
Local object arguments of local_sample. An enclosing binding gives a
local variable's storage address. The byte offset for .value follows
the aligned tag, and .u.v0.f0.value has a second tag. Only a pointer
variable undergoes an lvalue conversion for &(*x). In particular the
non-VLA operand of sizeof does not perform a second read.
-/
namespace NativeProof.LocalCSample
open LocalCFrame (Memory Visible initialized)
open LocalCEvaluation (Policy Files Inserts Ready)
open LocalCTransferLog (Clock)
open LocalCImages
open LocalCMove (Readable)

inductive Shape where
  | vector
  | key
  | pair
  | value
  | result
  deriving DecidableEq

def width : Shape → Nat
  | .pair => 48
  | _ => 24

def offset : Shape → Nat
  | .value => 8
  | .result => 16
  | _ => 0

inductive Gate where
  | always
  | row
  | success
  | previous
  deriving DecidableEq

structure Site where
  level : Nat
  gate : Gate
  id : Nat
  pointer : Bool
  name : String
  shape : Shape

def arg (s : Site) :=
  let suffix := match s.shape with
    | .value => ".value"
    | .result => ".u.v0.f0.value"
    | _ => ""
  (if s.pointer then "*" else "") ++ s.name ++ suffix

def statement (s : Site) :=
  let indent := if s.level = 1 then "    " else if s.level = 2 then "        " else "            "
  let guard := match s.gate with
    | .always => ""
    | .row => "if (row <= ROWS) "
    | .success => "if (local_guard(7, !!(!error && r.u.v0.f0.tag))) "
    | .previous => "if (local_guard(9, !!(old.tag))) "
  indent ++ guard ++ "local_sample(" ++ toString s.id ++ ", &(" ++ arg s ++
    "), sizeof(" ++ arg s ++ ")); /* local observation */"

-- The result of a separately evaluated local_guard is supplied only
-- for the two conditional projections. Row cleanup uses its own test.
def enabled (s : Site) (c : Clock) (test : Bool) : Bool :=
  match s.gate with
  | .always => true
  | .row => decide (c.row ≤ 35)
  | _ => test

def address (s : Site) (m : Memory) (slot : Nat) :=
  if s.pointer then scalar m slot 8 else slot + offset s.shape

def execute (s : Site) (c : Clock) (test : Bool) (slot : Nat) : Code :=
  if enabled s c test then
    let k := fun a => sample c s.id a (width s.shape)
    if s.pointer then observe slot 8 k else k (slot + offset s.shape)
  else .done ()

def result (s : Site) (p : Policy) (m : Memory) (f : Files) (c : Clock)
    (test : Bool) (slot : Nat) :=
  let a := address s m slot
  let n := width s.shape
  if enabled s c test then imageOut p m f (localParts c s.id a n) a n else f

structure Live (s : Site) (m : Memory) (slot : Nat) : Prop where
  pointer : s.pointer = true → Field m slot
  nonnull : address s m slot ≠ 0
  bound : address s m slot + width s.shape < 2^64
  readable : Readable m (address s m slot) (width s.shape)

variable {s : Site} {c : Clock} {test : Bool} {slot : Nat} {m : Memory}

theorem inserted (v : Visible) (a : Nat) :
    Inserts v (.done ()) (sample c s.id a (width s.shape)) := by
  rw [sample]
  split
  · rw [line]
    split
    · apply LocalCTransferLog.publishInserts
      exact LocalCEvaluation.sequence (k := fun _ => .done ()) (l := fun _ => LocalCTransferLog.closeLog true)
        (LocalCHex.inserted a _) (fun _ => LocalCTransferLog.closeInserts true)
    · exact .stop
  · exact .stop

theorem active (v : Visible) (p : Policy) (f : Files) (number : s.id < 2^32)
    (clock : CanOpen c) (row : c.row ≤ 35) (on : enabled s c test = true)
    (obj : Live s m slot) :
    Certified v p m f (execute s c test slot) (result s p m f c test slot) := by
  have size : width s.shape = 24 ∨ width s.shape = 48 := by cases s.shape <;> decide
  have read := sampleSafe v p f clock row number obj.nonnull obj.bound size obj.readable
  rw [execute, if_pos on, result, if_pos on]
  unfold address at read ⊢
  by_cases ptr : s.pointer = true
  · simp only [ptr, if_true] at read ⊢
    exact observeSafe (obj.pointer ptr).live (inserted v) read
  · simp only [if_neg ptr] at read ⊢
    exact read

theorem skipped (v : Visible) (p : Policy) (f : Files) (off : enabled s c test = false) :
    Certified v p m f (execute s c test slot) (result s p m f c test slot) := by
  simp only [execute, result, off, Bool.false_eq_true, if_false]
  exact ⟨.done, LocalCEvaluation.necessary (v := v) .done .done, .done⟩

theorem missingPointer (p : Policy) (f : Files) (ptr : s.pointer = true)
    (on : enabled s c test = true) {i : Nat} (within : i < 8)
    (bad : initialized (m (slot+i)) = false) :
    ¬ Ready p (execute s c test slot) m f := by
  simp only [execute, on, ptr, if_true]
  exact missing within bad

run_cmd do
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``active
  checkNativeProofAxioms ``skipped
  checkNativeProofAxioms ``missingPointer

end NativeProof.LocalCSample
