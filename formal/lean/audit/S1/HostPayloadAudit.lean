import HostPayloadReview

/-! An accepted run keeps the same heap reference counts at each
    prefix. Every final step leaves only the entry frame, and the
    result owns all original references with their multiplicities. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s : SharedHeap.State}
    {read : Tasks.Cell V → List Nat} {a : Tasks.Pool Q V} {refs : List Nat}
    {q : Q} {m : Tasks.Machine Q V F} {root n : Nat}

variable [DecidableEq V] {x y : Tasks.State Q V F} {b : Answers Q V F}
    {test : V → Bool} {v : V}

theorem residual (ok : Exact m b)
    (yes : review m b view read refs test n (Tasks.initial root q) = true)
    (run : Tasks.Reachable m (Tasks.initial root q) y) :
    ∃ k ≤ n, review m b view read refs test k y = true := by
  induction run with
  | refl => exact ⟨n,Nat.le_refl n,yes⟩
  | step prior step ih =>
    obtain ⟨k,le,h⟩ := ih
    cases step with
    | schedule active go =>
      cases k with
      | zero => contradiction
      | succ k =>
        have next := (fired ok (bounded prior) h).2 _ (.schedule active go)
        exact ⟨k,by omega,next.2⟩

theorem stable (ok : Exact m b) (good : Good s)
    (yes : review m b view read s.refs test n (Tasks.initial root q) = true)
    (run : Tasks.Reachable m (Tasks.initial root q) (.running a)) :
    Holds view read s a := by
  obtain ⟨k,_,h⟩ := residual ok yes run
  cases k with
  | zero => contradiction
  | succ k => exact (aligned good).mp (split h).1

theorem released (ok : Exact m b)
    (yes : review m b view read refs test n (Tasks.initial root q) = true)
    (run : Tasks.Reachable m (Tasks.initial root q) (.running a))
    (step : Tasks.Step m (.running a) (.exit v)) :
    Empty a ∧ test v = true ∧ refs.Perm (view.result v) := by
  obtain ⟨k,_,h⟩ := residual ok yes run
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨done,out⟩ := (fired ok (bounded run) h).2 _ step
    simp only [review,Bool.and_eq_true,decide_eq_true_eq] at out
    exact ⟨(clean run).mp done,out⟩

def Correct (m : Tasks.Machine Q V F) (view : View Q V)
    (read : Tasks.Cell V → List Nat) (s : SharedHeap.State) (test : V → Bool)
    (n root : Nat) (q : Q) :=
  Tasks.Bound.finishes m (fun z => test z = true ∧ s.refs.Perm (view.result z)) n
      (Tasks.initial root q) ∧
    ∀ a, Tasks.Reachable m (Tasks.initial root q) (.running a) →
      Holds view read s a ∧ ∀ v, Tasks.Step m (.running a) (.exit v) → Empty a

theorem sound (ok : Exact m b) (good : Good s)
    (yes : review m b view read s.refs test n (Tasks.initial root q) = true) :
    Correct m view read s test n root q :=
  ⟨finishes ok (Tasks.Selection.Terminal.Search.start root q) yes,
    fun _ run => ⟨stable ok good yes run,fun _ step => (released ok yes run step).1⟩⟩

#print axioms residual
#print axioms stable
#print axioms released
#print axioms sound
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
