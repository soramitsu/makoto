import LocalPhase
import ArenaFields

/-!
Project the five outputs onto the order of completed lines. The owner
line begins before lookup but ends after the reply. The generated
search opens before the argument samples and closes immediately
before the shared S marker. This schedule concerns LF completions,
independently of when a library flushes its buffer.
-/
namespace NativeProof.LocalOutputPlan
open LocalTimeline (Line guardAt samples)

-- Channel bytes in output.lines. The payload following a channel
-- byte retains the original line, including its LF.
def arena : Nat := 'A'.toNat
def plain : Nat := 'P'.toNat
def reply : Nat := 'R'.toNat
def shared : Nat := 'T'.toNat
def lookup : Nat := 'L'.toNat

structure Batch where
  insert : Bool
  tags : LocalPhase.Phase
  marks : Line
  search : PlainPlan.Row
  events : List ArenaTrace.Action
  fields : List ArenaFields.Target

def batches : List Batch :=
  (TableReplay.inputs.zip (LocalPhase.expected.zip (LocalTimeline.direct.zip
    (PlainPlan.rows.zip (ArenaTrace.plan.zip ArenaFields.expected))))).map
    fun (x, ps, ms, r, es, vs) => ⟨x.value.isSome, ps, ms, r, es, vs⟩

theorem aligned :
    TableReplay.inputs.length = 35 ∧ LocalPhase.expected.length = 35 ∧
    LocalTimeline.direct.length = 35 ∧ PlainPlan.rows.length = 35 ∧
    ArenaTrace.plan.length = 35 ∧ ArenaFields.expected.length = 35 ∧
    batches.length = 35 := by decide +kernel

def arguments (b : Batch) := if b.insert then [3,4] else [3]

def entry (b : Batch) : Line :=
  let t := b.search.purchases.length
  [(t,.outer 'B'.toNat 0), (t,.sample 1), (t,.sample 2), guardAt t 1 b.insert] ++
    samples t (arguments b) ++ [(t,.outer 'S'.toNat 0)]

-- All lookup markers precede the entry image. At the first generated
-- search result the clock still counts just the argument grants.
theorem boundaries :
    ∀ b ∈ batches, LocalPhase.clean b.tags = true ∧
      b.marks.take (5 + (arguments b).length) = entry b := by decide +kernel

def useLines : PlainPlan.Use → Nat
  | .probe .. => 2
  | .read .. => 1

def call (b : Batch) : List Nat :=
  -- Each shared U marker completes before its lookup line.
  b.tags.flatMap (fun _ => [shared,lookup]) ++
  List.replicate 4 shared ++ [plain] ++
  List.replicate (arguments b).length shared ++
  -- Q, S and E, plus P/C for a probe and R for each load.
  List.replicate (3 + (b.search.uses.map useLines).sum) plain ++
  List.replicate (b.marks.length - (4 + (arguments b).length)) shared ++
  [reply] ++ List.replicate (1 + b.events.length + b.fields.length) arena

def cleanup :=
  List.replicate LocalTimeline.cleanup.length shared ++
  List.replicate (1 + ArenaRecord.finalDrops.length) arena

def preamble (reuse : Bool) := if reuse then [arena] else []

def schedule (reuse : Bool) : List Nat :=
  preamble reuse ++ batches.flatMap call ++ cleanup

theorem split (reuse : Bool) (i : Nat) (lt : i < batches.length) :
    schedule reuse =
      preamble reuse ++ (batches.take i).flatMap call ++ call batches[i] ++
        (batches.drop (i+1)).flatMap call ++ cleanup := by
  have eq := List.take_append_drop i batches
  rw [List.drop_eq_getElem_cons lt] at eq
  have part := congrArg (List.flatMap call) eq
  rw [List.flatMap_append, List.flatMap_cons] at part
  rw [schedule, ← part]
  simp only [List.append_assoc]

theorem counts :
    let xs := schedule false
    xs.count arena = 442 ∧ xs.count plain = 388 ∧ xs.count reply = 35 ∧
    xs.count shared = 1523 ∧ xs.count lookup = 379 ∧
    cleanup = [shared,shared,shared,shared,arena,arena,arena,arena,arena] := by
  decide +kernel

theorem size (reuse : Bool) :
    (schedule reuse).length = if reuse then 2768 else 2767 := by
  cases reuse <;> decide +kernel

run_cmd do
  checkNativeProofAxioms ``aligned
  checkNativeProofAxioms ``boundaries
  checkNativeProofAxioms ``split
  checkNativeProofAxioms ``counts
  checkNativeProofAxioms ``size

end NativeProof.LocalOutputPlan
