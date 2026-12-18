import LocalCBucketInit

/-!
The retained CHECK after lookup_bucket compares before.len and
before.cap with c->len and c->cap. Each equality admits either operand
order. The second equality reloads c and only runs on equal lengths.
-/
namespace NativeProof.LocalCBucket
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Eval Inserts Ready Policy Files chain sequence necessary)
open LocalCMove (Public Writable Readable)
open LocalCImages (Code scalar)
open LocalCGuardLog (Lookup effect)
open LocalCTransferLog (Clock)
open LocalCAggregate (Separate saved event store preservedWord)
open LocalCLookupIO (appendEval)
open LocalCTest (word Permutation binary binary_kept Twin)
open LocalCMoveArgs (Emits loads pair)

structure Checks where
  lengthOrder : Permutation
  capOrder : Permutation

def equalAt (o : Permutation) (before cSlot off : Nat) :=
  binary o (· == ·) (.load (before+off) 8) (.field cSlot off 8)

def test (o : Checks) (before cSlot : Nat) :=
  (equalAt o.lengthOrder before cSlot 8).seq fun ok =>
    if ok then equalAt o.capOrder before cSlot 16 else .done false

def check (v : Visible) (o : Checks) (before cSlot : Nat) : Code :=
  (test o before cSlot).emit v fun ok => if ok then .done () else .stop

def addresses (o : Permutation) (before cSlot ptr off : Nat) :=
  pair o [before+off] [cSlot,ptr+off]

def comparisons (o : Checks) (before cSlot ptr : Nat) :=
  addresses o.lengthOrder before cSlot ptr 8 ++ addresses o.capOrder before cSlot ptr 16

variable {v : Visible} {m : Memory} {ptr cSlot before addr off x y : Nat}

theorem checkInserted (o : Checks) :
    Inserts v (check v o before cSlot) (check v o before cSlot) := by
  have both : Twin v (test o before cSlot) (test o before cSlot) := by
    apply Twin.same (binary_kept o.lengthOrder (· == ·) (.load (before+8) 8) (.field cSlot 8 8))
    intro ok
    cases ok
    · exact Twin.ret rfl
    · exact binary_kept o.capOrder (· == ·) (.load (before+16) 8) (.field cSlot 16 8)
  apply both
  rintro _ _ rfl
  split
  · exact .done
  · exact .stop

theorem equalReads (o : Permutation) (current : word v m cSlot 8 = some ptr)
    (localVal : word v m (before+off) 8 = some x) (field : word v m (ptr+off) 8 = some y) :
    Emits v m (equalAt o before cSlot off) (x == y) (addresses o before cSlot ptr off) := by
  have rhs : Emits v m (LocalCTest.scalar .program (.field cSlot off 8)) y [cSlot,ptr+off] :=
    Emits.seq (Emits.wordLoad current) (Emits.wordLoad field)
  rw [← List.append_nil (addresses _ _ _ _ _)]
  exact Emits.pairOf o (Emits.wordLoad localVal) rhs (Emits.ret _)

theorem shortCircuit (o : Checks) (current : word v m cSlot 8 = some ptr)
    (localLen : word v m (before+8) 8 = some x) (len : word v m (ptr+8) 8 = some y)
    (different : x ≠ y) :
    Emits v m (test o before cSlot) false (addresses o.lengthOrder before cSlot ptr 8) := by
  rw [← List.append_nil (addresses _ _ _ _ _)]
  apply Emits.seq (equalReads o.lengthOrder current localLen len)
  simp only [beq_iff_eq, different, ↓reduceIte]
  exact Emits.ret _

theorem bothReads (o : Checks) (current : word v m cSlot 8 = some ptr)
    (localLen : word v m (before+8) 8 = some x) (len : word v m (ptr+8) 8 = some x)
    (localCap : word v m (before+16) 8 = some y) (cap : word v m (ptr+16) 8 = some y) :
    Emits v m (test o before cSlot) true (comparisons o before cSlot ptr) := by
  apply Emits.seq (equalReads o.lengthOrder current localLen len)
  simpa only [beq_self_eq_true, ↓reduceIte] using equalReads o.capOrder current localCap cap

-- These are precisely the three words outside the local whose earlier
-- values are used across its initialization.
structure Matches (v : Visible) (m : Memory) (addr before cSlot ptr : Nat) : Prop where
  current : word v m cSlot 8 = some ptr
  len : word v m (ptr+8) 8 = some (scalar m (addr+8) 8)
  cap : word v m (ptr+16) 8 = some (scalar m (addr+16) 8)
  slotFree : Separate before cSlot 8
  lenFree : Separate before (ptr+8) 8
  capFree : Separate before (ptr+16) 8

theorem afterStore (o : Checks) (dst : Public v before 24) (live : Readable m addr 24)
    (metadata : Matches v m addr before cSlot ptr) :
    Emits v (saved m addr before) (test o before cSlot) true (comparisons o before cSlot ptr) := by
  obtain ⟨_,len,cap⟩ := beforeWords dst live
  exact bothReads o ((preservedWord metadata.slotFree m addr v).trans metadata.current)
    len ((preservedWord metadata.lenFree m addr v).trans metadata.len)
    cap ((preservedWord metadata.capFree m addr v).trans metadata.cap)

variable {c : Clock} {opened : Bool} {order : List Member} {base i slot : Nat}

theorem checkedBefore (p : Policy) (f : Files) (ok : Lookup c opened)
    (perm : order.Perm members) (table : Table base) (index : i < 4)
    (readIndex : word v m slot 8 = some i) (pub : Public v (entry base i) 24)
    (live : Readable m (entry base i) 24) (dst : Public v before 24) (space : Writable m before 24)
    (o : Checks) (metadata : Matches v m (entry base i) before cSlot ptr) :
    let addr := entry base i
    let after := saved m addr before
    let events := [LocalCEvaluation.Event.access (.load slot 8) (effect m slot 8),
      .access (.load addr 24) (effect m addr 24), event m addr before] ++
        loads after (comparisons o before cSlot ptr)
    let verify := fun _ : LocalCFrame.Effect => check v o before cSlot
    let raw := chain verify (chain (store before) (original v base slot))
    let measured := chain verify (chain (store before) (observed v base slot c opened order))
    Inserts v raw measured ∧ Ready p measured m f ∧
    Eval p raw m f () after f events ∧ Eval p measured m f () after (output p m f c addr) events := by
  obtain ⟨added,_,raw,measured,_⟩ :=
    initializeBefore p f ok perm table index readIndex pub live dst space
  let verify := fun _ : LocalCFrame.Effect => check v o before cSlot
  have next (g : Files) :
      let after := saved m (entry base i) before
      Eval p (check v o before cSlot) after g () after g (loads after (comparisons o before cSlot ptr)) := by
    dsimp only
    rw [← List.append_nil (loads _ _)]
    exact afterStore o dst live metadata (fun ok => if ok then .done () else .stop) (fun _ _ => rfl) .done
  have keep := sequence (k := verify) (l := verify) added (fun _ => checkInserted o)
  have run := appendEval (k := verify) measured (next _)
  exact ⟨keep,necessary keep run,appendEval (k := verify) raw (next f),run⟩

-- The loop header and the assignment to hit use the same test. Each
-- use loads c afresh, and neither constrains the operand order of the next.
variable {atSlot n : Nat}

def guard (o : Permutation) (atSlot cSlot : Nat) : LocalCTest.Read Bool :=
  binary o (fun a b => decide (a < b)) (.load atSlot 8) (.field cSlot 8 8)

theorem guardTwin (o : Permutation) : Twin v (guard o atSlot cSlot) (guard o atSlot cSlot) :=
  binary_kept o (fun a b => decide (a < b)) (.load atSlot 8) (.field cSlot 8 8)

theorem guardReads (o : Permutation) (current : word v m cSlot 8 = some ptr)
    (index : word v m atSlot 8 = some i) (len : word v m (ptr+8) 8 = some n) :
    Emits v m (guard o atSlot cSlot) (decide (i < n)) (pair o [atSlot] [cSlot,ptr+8]) := by
  have rhs : Emits v m (LocalCTest.scalar .program (.field cSlot 8 8)) n [cSlot,ptr+8] :=
    Emits.seq (Emits.wordLoad current) (Emits.wordLoad len)
  rw [← List.append_nil (pair _ _ _)]
  exact Emits.pairOf o (Emits.wordLoad index) rhs (Emits.ret _)

run_cmd do
  checkNativeProofAxioms ``checkInserted
  checkNativeProofAxioms ``equalReads
  checkNativeProofAxioms ``shortCircuit
  checkNativeProofAxioms ``bothReads
  checkNativeProofAxioms ``afterStore
  checkNativeProofAxioms ``checkedBefore
  checkNativeProofAxioms ``guardTwin
  checkNativeProofAxioms ``guardReads

end NativeProof.LocalCBucket
