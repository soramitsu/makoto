import LocalCHashLoop
import LocalCCandidate
import LocalCAggregate

/-!
The query observer and the retained hash loop start at the same key.
Metadata and payload come from memory, including the zero-width case.
The success contract is for the open file and ordinary live objects.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte window value)
open LocalCEvaluation (Eval Inserts Policy Files Event Ready necessary)
open LocalCImages (Code scalar)
open LocalCMove (Public Readable)
open LocalCStored (Address)
open LocalCAggregate (publicWord sliceLive slicePublic)
open LocalCCandidate (metadata Header Payload Order query queryOut querySafe)
open LocalCTest (word)
open LocalCGuardLog (Lookup)
open LocalCTransferLog (Clock)
open LocalCLookupIO (seq prefixEval prefixInserts)
open LocalLookup (hashes)

def payload (m : Memory) (s : Slots) :=
  let hdr := metadata m s.key
  (window m ⟨hdr.ptr,hdr.len⟩).map value

def selected (m : Memory) (s : Slots) := bucket (payload m s)

structure Entry (v : Visible) (m : Memory) (s : Slots) : Prop where
  head : Header m s.key
  bytes : Payload m s.key
  descriptor : Public v s.key 24
  exposed : Public v (metadata m s.key).ptr (metadata m s.key).len
  locals : Locals v m s
  ii : Address s.index
  hh : Address s.slot
  distinct : Separate s.index s.slot 8
  fixed : Outside s s.key 24
  content : Outside s (metadata m s.key).ptr (metadata m s.key).len

variable {v : Visible} {m u : Memory} {s : Slots} {c : Clock} {a n : Nat}

theorem size (m : Memory) (s : Slots) :
    (payload m s).length = (metadata m s.key).len := by simp [payload, window]

theorem single (pub : Public v a n) (live : Readable m a n) (j : Nat) (hj : j < n) :
    word v m (a+j) 1 = some (value (m (a+j))).val := by
  have pr : Public v (a+j) 1 := by
    intro k hk
    rw [show k = 0 by omega, Nat.add_zero]
    exact pub j hj
  have rd : Readable m (a+j) 1 := by
    intro k hk
    rw [show k = 0 by omega, Nat.add_zero]
    exact live j hj
  rw [publicWord pr rd]
  rfl

theorem fromMemory (env : Entry v m s) : Input v m s (metadata m s.key).ptr (payload m s) := by
  obtain ⟨small, _, nz⟩ := env.head.checked
  have fixed := env.fixed
  unfold Outside Separate at fixed
  refine ⟨env.locals,?_,?_⟩
  · rw [size]
    exact ⟨env.ii,env.hh,env.distinct,by unfold Outside Separate; omega,
      by unfold Outside Separate; omega,fun h => nz.resolve_left h,
      env.bytes.bound,env.content,small⟩
  · refine ⟨?_,?_,?_⟩
    · rw [Nat.zero_add, size]
      exact publicWord (slicePublic env.descriptor (off := 8) (by decide))
        (sliceLive env.head.live (off := 8) (by decide))
    · intro _
      exact publicWord (slicePublic env.descriptor (off := 0) (by decide))
        (sliceLive env.head.live (off := 0) (by decide))
    · intro j hj
      have lt : j < (metadata m s.key).len := by rwa [size] at hj
      simpa [payload,window,lt] using single env.exposed env.bytes.live j lt

def original (v : Visible) (c : Clock) (s : Slots) (o : Schedule) :=
  execute v c true false s o

def observed (v : Visible) (c : Clock) (s : Slots) (o : Schedule) (q : Order) :=
  seq (query q c false true s.key) (execute v c true true s o)

def output (p : Policy) (m : Memory) (f : Files) (c : Clock) (s : Slots) :=
  journal p c (metadata m s.key).ptr 0 (hashes (key (payload m s))) (queryOut p m f c s.key)

theorem queryLoop (p : Policy) (f : Files) (o : Schedule) (q : Order)
    (ok : Lookup c true) (fresh : c.row = 1 → f 5 = LocalStdioEffects.initial 5)
    (env : Entry v m s) (originalFiles : Files := f) :
    let raw := original v c s o
    let obs := observed v c s o q
    Inserts v raw obs ∧ Ready p obs m f ∧
    ∃ u es, Eval p raw m originalFiles () u originalFiles es ∧ Eval p obs m f () u (output p m f c s) es ∧
      es.length = 4 + 8 * (metadata m s.key).len ∧ Stable s m u ∧
      word v u s.index 8 = some (metadata m s.key).len ∧
      word v u s.slot 8 = some (selected m s).val := by
  have first := querySafe v p f q ok fresh env.head
  obtain ⟨added,_,u,es,raw,obs,count,same,index,slot⟩ :=
    checked o p originalFiles (queryOut p m f c s.key) ok (fromMemory env)
  rw [size] at count index
  have keep := prefixInserts first.inserted added
  have run := prefixEval first obs
  exact ⟨keep,necessary keep run,u,es,raw,run,count,same,index,slot⟩

run_cmd do
  checkNativeProofAxioms ``size
  checkNativeProofAxioms ``single
  checkNativeProofAxioms ``fromMemory
  checkNativeProofAxioms ``queryLoop

end NativeProof.LocalCHash
