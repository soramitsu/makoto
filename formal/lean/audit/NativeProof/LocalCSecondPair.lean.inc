import LocalCSecondMove
import LocalCSecondBind
import LocalCSecondGates

/-!
The key is released first. Only a nonempty argument consumes a log
entry and advances the clock. The serial is unchanged, even if a
former value address is now the key address.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Same used event count Command)
open LocalCCleanup (Kept Paired sampleAt sampled afterDrop afterDropRun)
open LocalCLookupIO (seq)
open LocalCReuse (Plan Place)

structure Finished (v : Visible) (m u : Memory) (base a b : Nat) (key val : List Byte) : Prop where
  state : State v u base (count key val) (count key val)
  keyGone : key ≠ [] → Gone u base (count key val) 0 a key.length
  valGone : val ≠ [] → Gone u base (count key val) (used 0 key) b val.length
  history : ∀ i, i < count key val → Same m u (event i) 32
  frame : ∀ j, Kept j → u j = m j

variable {v : Visible} {m s t u : Memory} {key val bs : List Byte} {total i ptr base a b : Nat} {c : Command}

theorem Step.kept (step : Step v m u base total i ptr bs) (idx : i ≤ 1)
    (place : Place ptr bs) (j : Nat) (keep : Kept j) : u j = m j := by
  by_cases nil : bs = []
  · rw [step.skip nil]
  have range := place.range nil
  have bound := step.state.bound
  apply step.frame
  unfold Kept at keep
  unfold Outside event
  omega

theorem Step.history (step : Step v m u base total i ptr bs) (place : Place ptr bs) (a : Nat) (lt : a < total) :
    Same m u (event a) 32 := by
  by_cases nil : bs = []
  · rw [step.skip nil]
    exact fun _ _ => rfl
  have range := place.range nil
  have bound := step.state.bound
  intro j hj
  apply step.frame
  unfold Outside event
  omega

def dropPair (v : Visible) (key val : List Byte) (audit : Bool) :=
  let n := count key val
  let c := time n 0
  let body := seq (vector v 4096 n 0 audit) (vector v 4120 n (used 0 key) audit)
  if audit then sampleAt c 39 4096 48 (sampleAt c 40 4096 24 body) else body

theorem pairRun (p : Policy) (env : Start v m base a b key val) :
    ∃ u, Paired v p m u (dropPair v key val false) (dropPair v key val true) ∧
      Finished v m u base a b key val := by
  have index : used 0 key ≤ 1 := by unfold used;split <;> decide
  have order : used 0 key ≤ count key val := by
    unfold count
    generalize used 0 key = idx
    unfold used
    split <;> omega
  obtain ⟨t,left,first⟩ := droppedVector p env.state env.left (.inl rfl) order env.first
  obtain ⟨u,right,last⟩ := droppedVector p first.state (secondVector env first)
    (.inr rfl) (Nat.le_refl _) (nextSlot env first)
  refine ⟨u,?_,last.state,fun ne => keptKey last env.plan ne (first.gone ne),
    last.gone,fun a h => (first.history env.plan.keyAt a h).trans (last.history env.plan.valAt a h),?_⟩
  · have ok := env.state.allowed
    have row : (time (count key val) 0).row ≤ 35 := by simp [time]
    have inner := sampled (site := 40) ok row env.state.row (by decide) (by decide)
      (by decide) (.inl rfl) env.left.live (left.thenDo right)
    exact sampled (site := 39) ok row env.state.row (by decide) (by decide)
      (by decide) (.inr rfl) env.pairLive inner
  · intro j keep
    exact (last.kept index env.plan.valAt j keep).trans
      (first.kept (by decide) env.plan.keyAt j keep)

def destroy (v : Visible) (a b : Nat) (key val : List Byte) (audit : Bool) :=
  let n := count key val
  let ret := if audit then afterDrop (time n n) (.done ()) else LocalCEvaluation.Tree.done ()
  let body := seq (dropPair v key val audit) ret
  seq (bindPair v a b key val) (if audit then beforeDrop key val body else body)

theorem destroyed (p : Policy) (call : Call v m base a b c) (fail : Denied v m s)
    (plan : Plan a b c.key c.val) :
    ∃ u, Paired v p s u (destroy v a b c.key c.val false) (destroy v a b c.key c.val true) ∧
      Finished v s u base a b c.key c.val := by
  obtain ⟨t,binding,env,frame⟩ := start p call fail plan
  obtain ⟨u,pair,done⟩ := pairRun p env
  have table : LocalCTableInit.Zero t 64 96 := by
    intro j hj
    rw [frame _ (by omega),fail.frame _ (by omega)]
    exact call.table _ hj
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

end NativeProof.LocalCSecond
