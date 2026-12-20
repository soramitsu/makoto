import LocalCSecondInsert
import LocalCSecondObserve
import LocalCCleanupPaired

/-!
Return from the second successful growth. The selected header and
the three untouched headers together justify the whole table image.
The call flag changes between the guards and the final observation.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory inside)
open LocalCPrepare (Same Answer Command count clockAt Untouched event block)
open LocalCAppend (target Returned checks expectSafe optional output)
open LocalCImages (CanOpen imageSafe imageOut)
open LocalCCleanup (Paired keepText)
open LocalCLookupIO (seq seqSafe)
open LocalCBucketEnd (initializedWord)
open LocalCEvaluation (Policy)
open LocalCMove (Readable)

variable {v : Visible} {m t w : Memory} {base a b n : Nat} {c : Command}

theorem afterGrowth (call : Call v m base a b c) (ins : c.insert = 1)
    (push : Push v m t base a b c.key c.val) : Answer v t c.key 0 1 1 := by
  have lookup := call.lookup
  rw [ins] at lookup
  exact ⟨(pushSame push (by decide)).wordAt lookup.selected,
    (pushSame push (by decide)).wordAt lookup.chain,
    (pushSame push (by decide)).wordAt lookup.pos,
    (pushSame push (by decide)).wordAt lookup.found,
    (pushSame push (by decide)).wordAt lookup.growth,
    (pushSame push (by decide)).wordAt lookup.capacity⟩

theorem readable (call : Call v m base a b c)
    (push : Push v m t base a b c.key c.val) (ret : Returned v t w) :
    Readable w 64 96 := by
  intro j hj
  rw [ret.same _ (by omega)]
  by_cases selected : inside ⟨target c.key,24⟩ (64+j)
  · simp only [inside] at selected
    simpa only [Nat.add_sub_of_le selected.1] using
      push.words.live (64+j-target c.key) (by omega)
  · rw [push.frame _ (by unfold Untouched block event;omega) (by omega) (by omega)
      (by simp only [inside] at selected;omega)]
    exact ⟨0,call.table j hj⟩

def returning (v : Visible) (audit : Bool) (n : Nat) :=
  let tail := if audit then seq (output ⟨2,n+1,false,false⟩) (checks v) else checks v
  let body := seq (LocalCInput.put v 880 [0,0,0,0]) tail
  if audit then seq (optional ⟨2,n+1,true,false⟩) body else body

theorem grantOpen (h : n ≤ 2) (active : Bool) : CanOpen ⟨2,n+1,active,false⟩ :=
  ⟨rfl,by simp,by simp,by change n+1 < 2^64;omega⟩

theorem returned (p : Policy) (call : Call v m base a b c)
    (push : Push v m t base a b c.key c.val) (answer : Answer v t c.key 0 1 1)
    (ok : c.refused ≠ 1) :
    ∃ w, Returned v t w ∧ Paired v p t w (returning v false (count c.key c.val))
      (returning v true (count c.key c.val)) := by
  have attempt := (pushSame push (by decide)).wordAt call.attempt
  obtain ⟨w,clear,test,ret⟩ := LocalCAppend.completed p push.counts.stat answer push.request attempt ok
  have row := (pushSame push (by decide)).wordAt call.row
  have stay {x k : Nat} (h : x+k ≤ 880 ∨ 884 ≤ x) : Same t w x k :=
    fun _ _ => ret.same _ (by omega)
  have before : clockAt t = ⟨2,count c.key c.val+1,true,false⟩ := by
    unfold clockAt
    rw [(initializedWord row).2,(initializedWord push.counts.tick).2,
      (initializedWord ((pushSame push (by decide)).wordAt call.active)).2]
    rfl
  have after : clockAt w = ⟨2,count c.key c.val+1,false,false⟩ := by
    unfold clockAt
    rw [(initializedWord ((stay (by decide)).wordAt row)).2,
      (initializedWord ((stay (by decide)).wordAt push.counts.tick)).2,
      (initializedWord ret.outside).2]
    rfl
  have bound := limit c.key c.val
  have live : CanOpen (clockAt t) := by rw [before];exact grantOpen bound true
  have small : (clockAt t).row ≤ 35 := by simp [before]
  refine ⟨w,ret,?_⟩
  simp only [returning,Bool.false_eq_true,if_false,if_true,← before,← after]
  apply Paired.before
  · intro g
    refine ⟨_,seqSafe (expectSafe v p t g live small (site := 7) (taken := 0)
      (by decide) (.inl rfl)) (seqSafe
      (expectSafe v p t _ live small (site := 8) (taken := 1) (by decide) (.inr rfl))
      (expectSafe v p t _ live small (site := 9) (taken := 0) (by decide) (.inl rfl))),?_⟩
    exact fun _ io => keepText (keepText (keepText io))
  apply (Paired.retain clear).thenDo
  apply Paired.before _ (Paired.retain test)
  intro g
  refine ⟨_,imageSafe v p g (by rw [after];exact grantOpen bound false) 69
    (by decide) (by decide) (readable call push ret),?_⟩
  intro f io i hi
  simp only [imageOut,LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega),io i hi]

run_cmd do
  checkNativeProofAxioms ``afterGrowth
  checkNativeProofAxioms ``readable
  checkNativeProofAxioms ``grantOpen
  checkNativeProofAxioms ``returned

end NativeProof.LocalCSecond
