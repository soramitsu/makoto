import LocalLookup
import LocalSelection

/-!
One independent lookup before each direct call. Read the old table
before executing the mutation. A failed write leaves the old table
in place. A matching empty key does not call the comparison routine.
-/
namespace NativeProof.LocalCaller
open TableReplay (Input Report inputs reports)
open HistoryTable (TableState Sound keyOK initial)
open LocalLookup (HashStep Candidate hash hashes candidates cursor result)
open LocalFlags (Flags)

structure Observation where
  steps : List HashStep
  probes : List Candidate
  slot : Nat
  len : Nat
  cap : Nat
  stop : Nat
  hit : Bool
  grows : Bool
  target : Nat
  deriving DecidableEq, Repr

def Observation.index (o : Observation) : Option Nat :=
  if o.hit then some o.stop else none

def Observation.requests (o : Observation) :=
  if o.grows then [48 * o.target] else []

def Observation.flags (o : Observation) (i : Input) : Flags :=
  let status := if i.value.isSome && !o.hit then some (!(o.grows && i.failAt == 1)) else none
  ⟨i.value.isSome, o.hit, status⟩

def selected (i : Input) : Fin 4 :=
  ⟨hash i.key, by rw [LocalLookup.hashed]; exact (SearchRead.bucket i.key).isLt⟩

theorem slot (i : Input) : selected i = SearchRead.bucket i.key :=
  Fin.ext (LocalLookup.hashed _)

def next (cap : Nat) (grows : Bool) :=
  if grows then (if cap = 0 then 1 else cap * 2) else cap

def lookup (t : TableState) (i : Input) : Observation :=
  let j := selected i
  let chain := t.buckets j
  let cap := t.capacity j
  let stop := cursor chain i.key
  let hit := decide (stop < chain.length)
  let grows := i.value.isSome && !hit && chain.length == cap
  ⟨hashes i.key, candidates chain i.key, j.val, chain.length, cap, stop,
    hit, grows, next cap grows⟩

-- Compute both the numeric miss cursor and the optional index. A
-- comparison of the optional result alone forgets the former.
theorem position (t : TableState) (i : Input) :
    let o := lookup t i
    o.index = result (t.buckets (selected i)) i.key ∧ o.stop = o.index.getD o.len := by
  let xs := t.buckets (selected i)
  have eq : (lookup t i).index = result xs i.key := by
    simp [lookup, Observation.index, result, xs]
  refine ⟨eq, ?_⟩
  dsimp only
  rw [eq, LocalLookup.located]
  exact LocalLookup.stopped xs i.key

theorem generated {t : TableState} {i : Input} (sound : Sound t) (key : keyOK i.key) :
    let o := lookup t i
    LocalLookup.decodeHash 0 o.steps = some o.slot ∧
    LocalLookup.decode i.key.length o.len 0 o.probes = some o.stop ∧
    SearchC.hash i.key = some o.slot ∧
    SearchC.locate (t.buckets (SearchRead.bucket i.key)) i.key = some o.index := by
  let xs := t.buckets (selected i)
  have small := Nat.lt_of_le_of_lt (Nat.le_trans (sound.room (selected i)) (sound.budget _))
    (show WideReserve.slots 48 < 2^64 by decide)
  have valid : PlainDecision.Valid (xs,i.key) := ⟨small, sound.keys _, key⟩
  obtain ⟨h, s⟩ := LocalLookup.projected _ _ valid
  obtain ⟨steps, probes⟩ := LocalLookup.replay xs i.key
  refine ⟨steps, probes, h, ?_⟩
  dsimp only
  rw [← slot, (position t i).1]
  exact s

-- The harness bounds next_cap again at eight. Prove machine-word
-- safety here without that fixture-specific restriction.
theorem fits {t : TableState} (sound : Sound t) (i : Input) :
    let o := lookup t i
    o.len ≤ o.cap ∧ o.cap ≤ o.target ∧ 48 * o.target < 2^64 ∧
      (o.grows = true → o.len < o.target) := by
  have small := sound.budget (selected i)
  have bound : 48 * (WideReserve.slots 48 * 2) < 2^64 := by decide
  refine ⟨sound.room _, ?_⟩
  simp only [lookup, next]
  split <;> rename_i h
  · split <;> simp only [Bool.and_eq_true, beq_iff_eq] at h <;> omega
  · simp [h]
    omega

-- This version does not read the archived reports.
def collect (t : TableState) : List Input → Option (List Observation)
  | [] => some []
  | i :: rest => do
    let first := lookup t i
    let r ← TableReplay.step MutationExecution.core t i
    let tail ← collect r.state rest
    return first :: tail

def before (t : TableState) (commands : List Input) (rs : List Report) :=
  List.zipWith (fun i old => lookup old i) commands (t :: rs.map TableReplay.decode)

theorem preceding (t : TableState) (commands : List Input) :
    collect t commands = (TableReplay.replay t commands).map (before t commands) := by
  induction commands generalizing t with
  | nil => rfl
  | cons i rest ih =>
    cases h : TableReplay.step MutationExecution.core t i with
    | none => simp [collect, TableReplay.execute, h]
    | some r =>
      simp only [collect, h, Option.bind_eq_bind, Option.bind_some, ih r.state]
      unfold TableReplay.replay
      cases tail : TableReplay.execute MutationExecution.core r.state rest with
      | none => simp [TableReplay.execute, h, tail]
      | some rs => simp [TableReplay.execute, h, tail, before, TableReplay.roundtrip]

def plan := before initial inputs reports

theorem direct : collect initial inputs = some plan := by
  rw [preceding, TableReplay.confirmed]
  rfl

run_cmd do
  checkNativeProofAxioms ``slot
  checkNativeProofAxioms ``position
  checkNativeProofAxioms ``generated
  checkNativeProofAxioms ``fits
  checkNativeProofAxioms ``preceding
  checkNativeProofAxioms ``direct

end NativeProof.LocalCaller
