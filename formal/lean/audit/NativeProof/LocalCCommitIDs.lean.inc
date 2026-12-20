import LocalCDispatchBytes
import LocalCAppendCall
import LocalCEntryAppend

/-!
incoming is an Entry with two adjacent size_t fields. Recover all
sixteen bytes from the caller's identity words, then retain the
single aggregate read used in c->entries[c->len++] = incoming.
-/
namespace NativeProof.LocalCCommit
open LocalCFrame (Visible Memory Byte window value)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Run used count)
open LocalCAppend (ident)
open LocalCMove (Readable)
open LocalCHash (encode encodeSize perform performInserts readEffect wordLoad)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCBucketEnd (initializedWord)

def ids (key val : List Byte) :=
  encode (ident 0 key) ++ encode (ident (used 0 key) val)

theorem width (key val : List Byte) : (ids key val).length = 16 := by
  simp [ids,encodeSize]

def incoming (v : Visible) (k : List Byte → Code) :=
  perform v (.load 6992 16) (fun e => k e.reads)

variable {m t : Memory} {v : Visible} {p : Policy} {k : List Byte → Code}
  {a id : Nat} {key val : List Byte}

theorem original (got : word v m a 8 = some id) :
    (window m ⟨a,8⟩).map value = encode id := by
  have e := LocalCDispatch.reencode ((window m ⟨a,8⟩).map value)
  have len : ((window m ⟨a,8⟩).map value).length = 8 := by simp [window]
  have same := (initializedWord got).2
  unfold LocalCImages.scalar at same
  rw [len,same] at e
  exact e.symm

theorem pair (left : word v m 6992 8 = some (ident 0 key))
    (right : word v m 7000 8 = some (ident (used 0 key) val)) :
    Readable m 6992 16 ∧ (window m ⟨6992,16⟩).map value = ids key val := by
  constructor
  · intro i hi
    by_cases lo : i < 8
    · exact (initializedWord left).1 i lo
    rw [show 6992 + i = 7000 + (i-8) by omega]
    exact (initializedWord right).1 (i-8) (by omega)
  · have joined : window m ⟨6992,16⟩ = window m ⟨6992,8⟩ ++ window m ⟨7000,8⟩ := by rfl
    rw [joined,List.map_append,original left,original right,ids]

theorem incomingInserts (added : ∀ xs, Inserts v (k xs) (k xs)) :
    Inserts v (incoming v k) (incoming v k) :=
  performInserts fun _ => added _

theorem incomingRun (s : Static v m)
    (left : word v m 6992 8 = some (ident 0 key))
    (right : word v m 7000 8 = some (ident (used 0 key) val))
    (added : ∀ xs, Inserts v (k xs) (k xs))
    (next : Run v p (k (ids key val)) m t) :
    Run v p (incoming v k) m t := by
  obtain ⟨live,eq⟩ := pair left right
  rw [← eq] at next
  obtain ⟨es,ran⟩ := next.exec
  obtain ⟨ok,step,same,_⟩ := wordLoad (LocalCAggregate.publicWord (s.pub (by decide)) live)
  refine ⟨incomingInserts added,.access (.load 6992 16) (readEffect m 6992 16) :: es,?_⟩
  intro f
  rw [incoming,perform,if_pos ok]
  apply LocalCEvaluation.Eval.access step
  rw [same]
  exact ran f

run_cmd do
  checkNativeProofAxioms ``width
  checkNativeProofAxioms ``original
  checkNativeProofAxioms ``pair
  checkNativeProofAxioms ``incomingInserts
  checkNativeProofAxioms ``incomingRun

end NativeProof.LocalCCommit
