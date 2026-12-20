import LocalCCleanupMove
import LocalCCleanupGates

/-!
Apply the two destructor calls in order. The first clock advances iff
the key owns an allocation. The second invocation reads the saved value
descriptor and the current registry, including a possible move to slot
zero. The live count reaches zero before returning to the caller.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Same used heap block event count)
open LocalCMove (Readable)
open LocalCAppend (Denied)
open LocalCLookupIO (seq)
open LocalCTest (word)

-- The release code can change the live and journal counts, first
-- registry entry, newly appended journal entries and input allocations.
-- The binding occupies the constructor scratch range only during drop.
def Kept (j : Nat) :=
  j < 864 ∨ (872 ≤ j ∧ j < 888) ∨ (932 ≤ j ∧ j < 4096) ∨
  (4144 ≤ j ∧ j < 4400) ∨ (4528 ≤ j ∧ j < 6984) ∨
  (6992 ≤ j ∧ j < 7048) ∨ (7080 ≤ j ∧ j < 8192) ∨ 8208 ≤ j

structure Finished (v : Visible) (m u : Memory) (key val : List Byte) : Prop where
  state : State v u (count key val) (count key val)
  keyGone : key ≠ [] → Gone u (count key val) 0 key.length
  valGone : val ≠ [] → Gone u (count key val) (used 0 key) val.length
  history : ∀ i, i < count key val → Same m u (event i) 32
  frame : ∀ j, Kept j → u j = m j

variable {v : Visible} {m s t u : Memory} {key val bs : List Byte} {total i : Nat}

theorem Step.kept (step : Step v m u total i bs) (idx : i ≤ 1)
    (size : bs.length ≤ 8) (j : Nat) (keep : Kept j) : u j = m j := by
  have bound := step.state.bound
  apply step.frame
  unfold Kept at keep
  unfold Outside event heap
  omega

theorem Step.history (step : Step v m u total i bs) (a : Nat) (lt : a < total) :
    Same m u (event a) 32 := by
  have bound := step.state.bound
  intro j hj
  apply step.frame
  unfold Outside event heap
  omega

def dropPair (v : Visible) (key val : List Byte) (audit : Bool) :=
  let n := count key val
  let c := time n 0
  let body := seq (vector v 4096 n 0 audit) (vector v 4120 n (used 0 key) audit)
  if audit then sampleAt c 39 4096 48 (sampleAt c 40 4096 24 body) else body

theorem pairRun (p : Policy) (env : Start v m key val) :
    ∃ u, Paired v p m u (dropPair v key val false) (dropPair v key val true) ∧
      Finished v m u key val := by
  have index : used 0 key ≤ 1 := by unfold used;split <;> decide
  have order : used 0 key ≤ count key val := by
    unfold count
    generalize used 0 key = idx
    unfold used
    split <;> omega
  obtain ⟨t,left,first⟩ := droppedVector p env.state env.left (.inl rfl) order env.first
  obtain ⟨u,right,last⟩ := droppedVector p first.state (secondVector env first)
    (.inr rfl) (Nat.le_refl _) (nextSlot env first)
  refine ⟨u,?_,last.state,fun ne => keptKey last env.left.bound ne (first.gone ne),
    last.gone,fun a h => (first.history a h).trans (last.history a h),?_⟩
  · have ok := env.state.allowed
    have row : (time (count key val) 0).row ≤ 35 := by simp [time]
    have inner := sampled (site := 40) ok row env.state.row (by decide) (by decide)
      (by decide) (.inl rfl) env.left.live (left.thenDo right)
    exact sampled (site := 39) ok row env.state.row (by decide) (by decide)
      (by decide) (.inr rfl) env.pairLive inner
  · intro j keep
    exact (last.kept index env.right.bound j keep).trans
      (first.kept (by decide) env.left.bound j keep)

def destroy (v : Visible) (key val : List Byte) (audit : Bool) :=
  let n := count key val
  let ret := if audit then afterDrop (time n n) (.done ()) else LocalCEvaluation.Tree.done ()
  let body := seq (dropPair v key val audit) ret
  seq (bindPair v key val) (if audit then beforeDrop key val body else body)

theorem destroyed (p : Policy) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (ready : ∀ i, i < count key val → Readable m (block i) 36) :
    ∃ u, Paired v p m u (destroy v key val false) (destroy v key val true) ∧
      Finished v m u key val := by
  obtain ⟨t,binding,env,frame⟩ := start p fail row empty ready
  obtain ⟨u,pair,done⟩ := pairRun p env
  have table : LocalCTableInit.Zero t 64 96 := by
    intro j hj
    rw [frame _ (by omega)]
    exact fail.table _ hj
  have tail := afterDropRun done.state.allowed (by simp [time])
    (Paired.retain (v := v) (p := p) (m := u) Run.skip)
  have body := beforeDropRun env table (pair.thenDo tail)
  refine ⟨u,(Paired.retain binding).thenDo body,done.state,done.keyGone,done.valGone,?_,?_⟩
  · intro i hi
    exact Same.trans (u := t) (fun _ _ => frame _ (by unfold event;omega)) (done.history i hi)
  · intro j h
    exact (done.frame j h).trans (frame j (by unfold Kept at h;omega))

run_cmd do
  checkNativeProofAxioms ``Step.kept
  checkNativeProofAxioms ``Step.history
  checkNativeProofAxioms ``pairRun
  checkNativeProofAxioms ``destroyed

end NativeProof.LocalCCleanup
