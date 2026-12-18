import LocalCBucket
import LocalCAggregate

/-!
Initialize before from the value returned by lookup_bucket. Both paths
read slot, read the selected bucket and write the local. Its fields are
words in the original memory, even if the store changes that memory.
-/
namespace NativeProof.LocalCBucket
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Event Eval Inserts Ready Policy Files chain sequence necessary)
open LocalCMove (Public Writable Readable)
open LocalCImages (scalar)
open LocalCGuardLog (Lookup effect)
open LocalCTransferLog (Clock)
open LocalCAggregate (saved written event store storeInserts storeEval wordAt)
open LocalCLookupIO (appendEval)
open LocalCTest (word)

variable {v : Visible} {m : Memory} {addr before base i slot : Nat}
  {c : Clock} {opened : Bool} {order : List Member}

theorem beforeWords (pub : Public v before 24) (live : Readable m addr 24) :
    word v (saved m addr before) before 8 = some (scalar m addr 8) ∧
    word v (saved m addr before) (before+8) 8 = some (scalar m (addr+8) 8) ∧
    word v (saved m addr before) (before+16) 8 = some (scalar m (addr+16) 8) :=
  ⟨wordAt pub live (off := 0) (by decide), wordAt pub live (by decide), wordAt pub live (by decide)⟩

theorem initializeInserted (dst : Public v before 24) :
    Inserts v (chain (store before) (original v base slot))
      (chain (store before) (observed v base slot c opened order)) :=
  sequence inserted (storeInserts dst)

theorem initializeBefore (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm members) (table : Table base) (index : i < 4)
    (readIndex : word v m slot 8 = some i) (pub : Public v (entry base i) 24)
    (live : Readable m (entry base i) 24) (dst : Public v before 24) (space : Writable m before 24) :
    let addr := entry base i
    let wrote := written m addr before
    let after := saved m addr before
    let events := [Event.access (.load slot 8) (effect m slot 8),
      .access (.load addr 24) (effect m addr 24), event m addr before]
    let raw := chain (store before) (original v base slot)
    let measured := chain (store before) (observed v base slot c opened order)
    Inserts v raw measured ∧ Ready p measured m f ∧
    Eval p raw m f wrote after f events ∧ Eval p measured m f wrote after (output p m f c addr) events ∧
    word v after before 8 = some (scalar m addr 8) ∧
    word v after (before+8) 8 = some (scalar m (addr+8) 8) ∧
    word v after (before+16) 8 = some (scalar m (addr+16) 8) := by
  obtain ⟨_,_,raw,measured⟩ := caller p f ok perm table index readIndex pub live
  have run := appendEval (k := store before) measured (storeEval p _ (entry base i) space)
  exact ⟨initializeInserted dst, necessary (initializeInserted dst) run,
    appendEval (k := store before) raw (storeEval p f (entry base i) space), run, beforeWords dst live⟩

run_cmd do
  checkNativeProofAxioms ``beforeWords
  checkNativeProofAxioms ``initializeInserted
  checkNativeProofAxioms ``initializeBefore

end NativeProof.LocalCBucket
