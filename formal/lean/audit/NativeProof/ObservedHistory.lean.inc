import HistorySequences

/-!
Recheck every attempted call using the previous post-call snapshot, including
after a refused request. Four concrete fields make equality decidable without
postulating an equality oracle for functions on bucket indices.
-/
namespace NativeProof.ObservedHistory
open GetAllocation SearchRead HistoryTable HistoryRun

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

variable {α : Type}

def four (f : Fin 4 → α) : Four α := ⟨f 0, f 1, f 2, f 3⟩
def index (v : Four α) (i : Fin 4) : α :=
  if i = 0 then v.a else if i = 1 then v.b else if i = 2 then v.c else v.d

theorem index_four (f : Fin 4 → α) : index (four f) = f := by
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  funext i
  rcases all i with h | h | h | h <;> simp [h, index, four]

structure Snapshot where
  buckets : Four Chain
  capacity : Four Nat
  history : Stack
  deriving DecidableEq

def extract (s : State) : Snapshot := ⟨four s.table.buckets, four s.table.capacity, s.stack⟩
def unpack (snap : Snapshot) : State := ⟨⟨index snap.buckets, index snap.capacity⟩, snap.history⟩

theorem roundtrip (s : State) : unpack (extract s) = s := by
  simp [unpack, extract, index_four]

def observe (s : Snapshot) (cmd : Command) (fault : Nat) : Option (Reply × Nat × Snapshot) := do
  let r ← execute (unpack s) fault cmd
  return (r.reply, r.calls.length, extract r.state)

theorem observation (s next : Snapshot) (cmd : Command) (fault n : Nat) (reply : Reply)
    (seen : observe s cmd fault = some (reply, n, next)) :
    ∃ r, execute (unpack s) fault cmd = some r ∧ r.state = unpack next ∧
      r.reply = reply ∧ r.calls.length = n := by
  cases step : execute (unpack s) fault cmd with
  | none => simp [observe, step] at seen
  | some r =>
    simp [observe, step] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    exact ⟨r, rfl, (roundtrip _).symm, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``index_four
  checkNativeProofAxioms ``roundtrip
  checkNativeProofAxioms ``observation

@observations@

end NativeProof.ObservedHistory
