import LocalCBucketFinish
import LocalCScanState

/-!
Recover the input words for hit, grows, next_cap and lookup_end from
the memory before the search. The extra words and the writable storage
for the three assignments must survive repeated writes to at and k.
-/
namespace NativeProof.LocalCBucketEnd
open LocalCFrame (Visible Memory)
open LocalCTest (word)
open LocalCMove (Writable)
open LocalCEvaluation (Policy Files Inserts Ready Eval matchesFiles)
open LocalCTransferLog (Clock)
open LocalCGuardLog (Lookup)
open LocalCSearch (Outside)

structure Before (v : Visible) (m : Memory) (scan : LocalCSearch.Slots) (s : Slots)
    (slot insert cap : Nat) : Prop where
  indexSlot : s.loc .atIndex = scan.i
  ownerSlot : s.loc .owner = scan.owner
  layout : Layout v s
  space : ∀ j, dest j → Writable m (region s j).base (region s j).size
  free : ∀ j, dest j → Outside scan (region s j).base (region s j).size
  slotRead : word v m (s.loc .slot) 8 = some slot
  insertRead : word v m s.insert 8 = some insert
  capRead : word v m (s.ptr+16) 8 = some cap
  slotFree : Outside scan (s.loc .slot) 8
  insertFree : Outside scan s.insert 8
  capFree : Outside scan (s.ptr+16) 8

variable {v : Visible} {m u : Memory} {s : Slots} {scan : LocalCSearch.Slots}
  {base slot insert cap n j : Nat} {d : Data}

theorem Before.atExit (env : Before v m scan s slot insert cap)
    (initial : LocalCSearch.Start v m scan base s.ptr n)
    (exit : LocalCSearch.State v m u scan j) :
    State v u s (start s ⟨slot,j,insert,n,cap⟩) := by
  refine ⟨env.layout,?_,?_⟩
  · intro i dst k hk
    rw [exit.same.cell (env.free i dst) hk]
    exact env.space i dst k hk
  · intro i x got
    cases i with
    | insert =>
      cases got
      exact exit.same.word env.insertFree env.insertRead
    | len =>
      cases got
      exact exit.same.word initial.lengthRange initial.length
    | cap =>
      cases got
      exact exit.same.word env.capFree env.capRead
    | arg arg =>
      cases arg with
      | hit | grows | nextCap => contradiction
      | slot =>
        cases got
        exact exit.same.word env.slotFree env.slotRead
      | owner =>
        cases got
        change word v u (s.loc .owner) 8 = some s.ptr
        rw [env.ownerSlot]
        exact exit.same.word initial.ownerRange initial.current
      | atIndex =>
        cases got
        change word v u (s.loc .atIndex) 8 = some j
        rw [env.indexSlot]
        exact exit.slot

theorem otherStreams (p : Policy) (m : Memory) (f g : Files) (c : Clock)
    (io : matchesFiles f g) : matchesFiles f (output p m g c s.loc) := by
  intro i hi
  have transfer : i ≠ 4 := by omega
  have lookup : i ≠ 5 := by omega
  simp only [output, LocalCGuardLog.send, LocalCGuardLog.marked, LocalCImages.textOut,
    LocalCHex.emit, LocalCEvaluation.put, if_neg transfer, if_neg lookup]
  exact io i hi

theorem finishedPair (p : Policy) (f g : Files) (io : matchesFiles f g) (o : Order)
    (st : State v m s (start s d)) (bound : d.cap ≤ 8) (room : d.grows = true → d.cap ≤ 4)
    (owners : Owners base) (index : d.slot < 4) (selected : s.ptr = owner base d.slot)
    {c : Clock} {opened : Bool} (ok : Lookup c opened)
    {order : List Arg} {display : List Field} (perm : order.Perm labels) (either : display.Perm fields) :
    let after := last m s d
    let raw := segment v o s (.done ())
    let measured := segment v o s (call c opened true base s.loc order display)
    State v after s (finish s d) ∧ Inserts v raw measured ∧ Ready p measured m g ∧
    matchesFiles f (output p after g c s.loc) ∧ Eval p raw m f () after f (events m o s d) ∧
    Eval p measured m g () after (output p after g c s.loc) (events m o s d) := by
  obtain ⟨state,added,ready,_,ran⟩ :=
    finished p g o st bound room owners index selected ok perm either
  exact ⟨state,added,ready,otherStreams p _ f g c io,
    segmentEval o st ((accepted bound).mpr room) .done,ran⟩

run_cmd do
  checkNativeProofAxioms ``Before.atExit
  checkNativeProofAxioms ``otherStreams
  checkNativeProofAxioms ``finishedPair

end NativeProof.LocalCBucketEnd
