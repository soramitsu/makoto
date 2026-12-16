import MutationCore

/-!
Two projected C callers with calls, normal returns and local drops.
Descriptor assignment copies a value and field assignment updates the
local object. K and V may include allocation identities. The callees
and drops are kept visible, including the zero descriptor substituted
for the returned payload before the removed pair is destroyed.
-/
namespace NativeProof.DispatchC
open GetAllocation (Bytes)
open MutationCore (Trace)

inductive Event (K V : Type) where
  | done (reply : Except Unit (Option V))
  | hash (key : K) (next : Nat → Event K V)
  | find (slot : Nat) (key : K) (next : Option Nat → Event K V)
  | replace (slot index : Nat) (data : V) (next : V → Event K V)
  | append (slot : Nat) (entry : K × V) (next : Bool → Event K V)
  | erase (slot index : Nat) (next : K × V → Event K V)
  | dropKey (key : K) (next : Event K V)
  | dropEntry (entry : K × V) (next : Event K V)

variable {K V : Type}

def insert (v1 : K) (v2 : V) : Event K V :=
@insert@

def remove (zero : V) (v1 : K) : Event K V :=
@remove@

def calls (zero : V) (k : K) : Option V → Event K V
  | some v => insert k v
  | none => remove zero k

-- The descriptor being dropped can differ from the returned descriptor
-- even if both contain the same bytes. On a miss, ownership of the new
-- pair passes to append regardless of that call's result.
theorem transfer (zero : V) (k : K) (v : Option V) :
    calls zero k v = .hash k (fun h =>
      .find (h % 4) k fun pos =>
        match pos, v with
        | some i, some data => .replace (h % 4) i data fun old =>
          .dropKey k (.done (.ok (some old)))
        | some i, none => .erase (h % 4) i fun e =>
          .dropEntry (e.1, zero) (.done (.ok (some e.2)))
        | none, some data => .append (h % 4) (k, data) fun ok =>
          if ok then .done (.ok none) else .done (.error ())
        | none, none => .done (.ok none)) := by
  cases v <;> apply congrArg (Event.hash k) <;> funext h <;>
    apply congrArg (Event.find (h % 4) k) <;> funext pos <;> cases pos
  · rfl
  · rfl
  · apply congrArg (Event.append (h % 4) _)
    funext ok
    cases ok <;> rfl
  · rfl

-- A drop is assumed to return normally and preserve unrelated storage.
-- Its argument has already been checked in the stronger transfer theorem.
def observe : Event Bytes Bytes → Trace
  | .done r => .done r
  | .hash k next => .hash k (fun h => observe (next h))
  | .find slot k next => .find slot k (fun i => observe (next i))
  | .replace slot i v next => .replace slot i v (fun old => observe (next old))
  | .append slot e next => .append slot e (fun ok => observe (next ok))
  | .erase slot i next => .erase slot i (fun e => observe (next e))
  | .dropKey _ next | .dropEntry _ next => observe next

def start (k : Bytes) (v : Option Bytes) := observe (calls [] k v)

def afterHash (k : Bytes) (v : Option Bytes) (slot : Nat) : Trace :=
  if slot < 4 then
    .find slot k fun pos =>
      match pos, v with
      | some i, some data => .replace slot i data (fun old => .done (.ok (some old)))
      | some i, none => .erase slot i (fun e => .done (.ok (some e.2)))
      | none, some data => .append slot (k, data) (fun ok =>
          if ok then .done (.ok none) else .done (.error ()))
      | none, none => .done (.ok none)
  else .fault

theorem bridge (k : Bytes) (v : Option Bytes) :
    MutationCore.expected k v = .hash k (afterHash k v) := by rfl

-- The C array subscript always uses the remainder. Only a proof that
-- hash returns less than four permits eliminating this operation.
theorem control (k : Bytes) (v : Option Bytes) :
    start k v = .hash k (fun slot => afterHash k v (slot % 4)) := by
  rw [start, transfer, observe]
  apply congrArg (Trace.hash k)
  funext h
  rw [afterHash, if_pos (Nat.mod_lt _ (by decide)), observe]
  apply congrArg (Trace.find (h % 4) k)
  funext pos
  cases v <;> cases pos
  · rfl
  · rfl
  · apply congrArg (Trace.append (h % 4) _)
    funext ok
    cases ok <;> rfl
  · rfl

run_cmd do
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``bridge
  checkNativeProofAxioms ``control

@edits@

-- An in-range but wrong subscript can silently redirect a mutation.
-- Both candidate chains have a second element. Only bucket three holds
-- the query key and there is no key 79 in either chain.
private def chains : Nat → SearchRead.Chain
  | 1 => [([65],[11]), ([69],[12])]
  | 3 => [([63],[2]), ([67],[3]), ([71],[4]), ([75],[5])]
  | _ => []

theorem fixture :
    (∀ e ∈ chains 1, SearchRead.bucket e.1 = 1) ∧
    (∀ e ∈ chains 3, SearchRead.bucket e.1 = 3) ∧
    SearchExecution.hash [67] = some 3 ∧ SearchExecution.hash [79] = some 3 ∧
    SearchExecution.locate (chains 1) [67] = some none ∧
    SearchExecution.locate (chains 3) [67] = some (some 1) ∧
    SearchExecution.locate (chains 3) [79] = some none ∧
    (chains 1)[1]? = some ([69],[12]) ∧ (chains 3)[3]? = some ([75],[5]) := by
  decide +kernel

private def searched (caller : Event Bytes Bytes) : Option (Event Bytes Bytes) := do
  let .hash k next := caller | failure
  let h ← SearchExecution.hash k
  let .find slot q resume := next h | failure
  let pos ← SearchExecution.locate (chains slot) q
  return resume pos

private def pushed (caller : Event Bytes Bytes) (ok : Bool) : Option (Nat × Event Bytes Bytes) := do
  let .append slot _ next ← searched caller | failure
  return (slot, next ok)

theorem changedIndices :
    pushed (missed [67] [7]) true = some (3, .done (.ok none)) ∧
    searched (redirected [67] [7]) =
      some (.replace 1 1 [7] fun old => .dropKey [67] (.done (.ok (some old)))) ∧
    pushed (wrongAppend [79] [7]) false = some (1, .done (.error ())) ∧
    searched (wrongErase [] [67]) =
      some (.erase 3 3 fun e => .dropEntry (e.1, []) (.done (.ok (some e.2)))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem changedInsert :
    searched (wrongReturn [67] [7]) =
      some (.replace 3 1 [7] fun _ => .dropKey [67] (.done (.ok (some [7])))) ∧
    searched (keptKey [67] [7]) =
      some (.replace 3 1 [7] fun old => .done (.ok (some old))) ∧
    pushed (reversed [79] [7]) false = some (3, .done (.ok none)) ∧
    pushed (reversed [79] [7]) true = some (3, .done (.error ())) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Omitting the field overwrite sends the very descriptor returned to
-- the caller into the pair destructor. Omitting the destructor instead
-- preserves the reply but loses the key drop.
theorem changedRemove :
    searched (stale [] [67]) =
      some (.erase 3 1 fun e => .dropEntry e (.done (.ok (some e.2)))) ∧
    searched (lostValue [] [67]) =
      some (.erase 3 1 fun e => .dropEntry (e.1, []) (.done (.ok (some [])))) ∧
    searched (keptPair [] [67]) =
      some (.erase 3 1 fun e => .done (.ok (some e.2))) := by
  exact ⟨rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``fixture
  checkNativeProofAxioms ``changedIndices
  checkNativeProofAxioms ``changedInsert
  checkNativeProofAxioms ``changedRemove

end NativeProof.DispatchC
