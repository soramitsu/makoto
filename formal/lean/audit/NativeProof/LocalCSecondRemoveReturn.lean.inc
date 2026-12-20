import LocalCSecondRemoveCall
import LocalCSecondSetup

/-!
Use the returning descriptor and actual row-two event clock at both
header observations. The empty branch keeps the original registries
and serial and clears inside without touching the caller's query.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (count Run Answer Same clockAt)
open LocalCEvaluation (Policy)
open LocalCImages (CanOpen imageOut imageSafe sampleSafe)
open LocalCCleanup (Paired clearInside keepText)
open LocalCAppend (setup inputs output expect expectSafe)
open LocalCReuse (Ready Plan identities)
open LocalCLookupIO (seq seqSafe)
open LocalCTransferLog (Clock)
open LocalCTest (word)

def time (key : List Byte) (active : Bool) : Clock := ⟨2,count key [],active,false⟩

def call (v : Visible) (key : List Byte) (audit : Bool) :=
  let c := time key true
  let clear := LocalCInput.put v 880 [0,0,0,0]
  if audit then
    seq (inputs c) (seq (branch v true c)
      (seq (expect c 9 0) (seq clear (seq (output (time key false)) (checks v)))))
  else seq (branch v false c) (seq clear (checks v))

structure Returned (v : Visible) (m t : Memory) (base a b rows r : Nat) (key : List Byte) : Prop where
  ready : Ready v t base a b ⟨rows,0,r,key,[]⟩
  answer : Answer v t key 0 0 0
  req : word v t 7032 8 = some 0
  bucket : word v t 7040 8 = some 0
  frame : ∀ j, j < 880 ∨ 884 ≤ j → t j = m j

variable {v : Visible} {m t : Memory} {base a b rows r : Nat} {key : List Byte}

theorem live (key : List Byte) (active : Bool) : CanOpen (time key active) := by
  have bound := limit key []
  exact ⟨rfl,by simp [time],by simp [time],by change count key [] < 2^64;omega⟩

theorem preserve (entry : Call v m base a b ⟨rows,0,r,key,[]⟩) (plan : Plan a b key [])
    (clear : LocalCAppend.Returned v m t) : Returned v m t base a b rows r key := by
  have keep {x n : Nat} (ok : x+n ≤ 880 ∨ 884 ≤ x) : Same m t x n :=
    fun _ _ => clear.same _ (by omega)
  have frame (j : Nat) (h : Fixed j) := clear.same j h.1
  have left := keepObject entry.registry.left (by decide) (by decide) (by decide) frame
  have right := keepObject entry.registry.right (by
    change LocalCPrepare.used 0 key ≤ 1
    unfold LocalCPrepare.used
    split <;> decide) (by decide) (by decide) frame
  have old := entry.registry.ids.counts
  have counts : LocalCRegrant.Counts v t (count key []) (base + count key []) :=
    ⟨old.stat.after clear.mapped,(keep (by decide)).wordAt old.live,
      (keep (by decide)).wordAt old.serial,(keep (by decide)).wordAt old.tick⟩
  exact ⟨⟨⟨left,right,identities left right plan counts⟩,(keep (by decide)).wordAt entry.flag,
    (keep (by decide)).wordAt entry.attempt,(keep (by decide)).wordAt entry.row,
    (keep (by decide)).wordAt entry.total,clear.outside,(keep (by decide)).wordAt entry.drops,
    (keep (by decide)).wordAt entry.fields,(keep (by decide)).wordAt entry.descriptors,
    LocalCAppend.keepGrant entry.spare (keep (by decide)),
    fun j hj => (clear.same _ (by omega)).trans (entry.table j hj),
    fun j hj => (clear.same _ (by omega)).trans (entry.owners j hj)⟩,
    LocalCAppend.sameAnswer entry.lookup (keep (by decide)),(keep (by decide)).wordAt entry.clear,
    (keep (by decide)).wordAt entry.bucket,clear.same⟩

theorem returned (p : Policy) (entry : Call v m base a b ⟨rows,0,r,key,[]⟩)
    (plan : Plan a b key []) :
    ∃ t, Paired v p m t (call v key false) (call v key true) ∧ Returned v m t base a b rows r key := by
  have s := entry.registry.ids.counts.stat
  obtain ⟨t,reset,done⟩ := clearInside p s
  have post := preserve entry plan done
  have pass := verified p post.answer post.req
  have inside := live key true
  have step := dispatched p inside (by simp [time]) entry.flag (borrowed p s entry.registry.left entry.table)
  refine ⟨t,?_,post⟩
  simp only [call,Bool.false_eq_true,if_true,if_false]
  apply Paired.before
  · intro g
    refine ⟨_,seqSafe (imageSafe v p g inside 66 (by decide) (by decide)
      (LocalCTableInit.zeroReadable entry.table)) (seqSafe
      (sampleSafe v p _ inside (site := 1) (by simp [time]) (by decide) (by decide) (by decide)
        (.inl rfl) entry.registry.left.header)
      (sampleSafe v p _ inside (site := 2) (by simp [time]) (by decide) (by decide) (by decide)
        (.inl rfl) entry.registry.right.header)),?_⟩
    intro f io i hi
    simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]
  apply step.thenDo
  apply Paired.before
  · intro g
    exact ⟨_,expectSafe v p m g inside (by simp [time]) (site := 9) (by decide) (.inl rfl),
      fun _ io => keepText io⟩
  apply (Paired.retain reset).thenDo
  apply Paired.before _ (Paired.retain pass)
  intro g
  refine ⟨_,imageSafe v p g (live key false) 69 (by decide) (by decide)
    (LocalCTableInit.zeroReadable post.ready.table),?_⟩
  intro f io i hi
  simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]

run_cmd do
  checkNativeProofAxioms ``live
  checkNativeProofAxioms ``preserve
  checkNativeProofAxioms ``returned

end NativeProof.LocalCSecond.Remove
