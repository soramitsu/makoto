import HostGrantedLive

/-! The answer table may omit some replies. A passing reference check
    supplies its entire branching tree. On that same tree, a second
    rejected ownership policy cannot satisfy the semantic judgment,
    regardless of how much time its terminal proof allows. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {a r : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {s t u : State} {x y : Tasks.State Q V F} {q : Q} {root n k : Nat} {v : V}
variable [DecidableEq V] {other : Policy Q V} {startHeap : State} {target : V → Bool}
    {depth : Nat}

theorem needed (ok : Exact m b)
    (source : check m b policy o test n (Tasks.initial root q) s = true)
    (correct : Safe m other o target n root q startHeap) :
    check m b other o target n (Tasks.initial root q) startHeap = true := by
  suffices ∀ j k, k + j = n → ∀ r t, History m other o root q startHeap k (.running r) t →
      check m b other o target j (.running r) t = true from
    this n 0 (by omega) _ _ .start
  intro j
  induction j with
  | zero =>
    intro k eq r t path
    exact Payload.Inventory.counted.mpr (correct.live k (by omega) r t path).counts
  | succ j ih =>
    intro k eq r t path
    have actual := (tracked path).2
    obtain ⟨_,h⟩ := (cover ok source (by omega : k ≤ n)).mp actual
    have visit := residual ok source h (by omega)
    rw [show n-k = j+1 by omega,check] at visit
    split at visit <;> try contradiction
    rename_i xs made
    have nonempty := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp visit).1).2
    rw [check,made]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Payload.Inventory.counted.mpr (correct.live k (by omega) r t path).counts,nonempty⟩,?_⟩
    apply List.all_eq_true.mpr
    intro y mem
    have go := (successors ok (bounded (project (tracked path).1)) made).mp mem
    obtain ⟨u,seen,next⟩ := (correct.progress k (by omega) r t path).2 y go
    refine (Option.any_eq_true ..).mpr ⟨u,seen,?_⟩
    cases y with
    | running z => exact ih (k+1) (by omega) z u next
    | fault => contradiction
    | exit v =>
      obtain ⟨permit,empty,pass,paid⟩ := correct.done k (by omega) r t v path go
      obtain ⟨w,complete,closed,_⟩ := paid t.roots (.refl _)
      rw [after,if_pos ((allowed (project (tracked path).1)).mpr permit),complete] at seen
      cases seen
      simp [check,empty,pass,closed.clear]

theorem completeWindow (done : Sweep.Safe m policy o test depth root q s) :
    Safe m policy o test n root q s := by
  have lift : ∀ k x, HostLive.StaticFlow.CellStep.Mutex.Accept.Joined.Path
      (Tasks.Step m) (Tasks.initial root q) k x → ∃ t, History m policy o root q s k x t := by
    intro k x run
    induction run with
    | here => exact ⟨s,.start⟩
    | more _ go prior =>
      obtain ⟨_,path⟩ := prior
      cases go with
      | schedule active fired =>
        obtain ⟨_,seen⟩ := done.progress _ _ _ (tracked path).1 (.schedule active fired)
        exact ⟨_,.next path (.schedule active fired) seen⟩
  have paid {k x t} (h : History m policy o root q s k x t) :
      ∃ j, Tasks.Bound.finishes m (fun z => test z = true) j x := by
    induction h with
    | start => exact ⟨_,done.ends⟩
    | next _ go _ ih =>
      obtain ⟨j,funded⟩ := ih
      cases j with
      | zero => contradiction
      | succ => exact ⟨_,funded.2 _ go⟩
  refine ⟨fun k _ x => ⟨lift k x,fun ⟨_,a⟩ => (tracked a).2⟩,?_,
    fun _ _ _ h => done.conserved _ _ (tracked h).1,
    fun _ _ _ _ h => done.live _ _ (tracked h).1,?_,
    fun _ _ _ _ _ h => done.done _ _ _ (tracked h).1⟩
  · intro k _ why path
    obtain ⟨_,prior⟩ := lift _ _ path
    obtain ⟨j,stop⟩ := paid prior
    cases j <;> contradiction
  intro k _ r t path
  obtain ⟨j,current⟩ := paid path
  cases j with
  | zero => contradiction
  | succ =>
    refine ⟨current.1,fun y step => ?_⟩
    obtain ⟨_,op⟩ := done.progress _ _ _ (tracked path).1 step
    exact ⟨_,op,.next path step op⟩

theorem rejected (ok : Exact m b)
    (source : check m b policy o test n (Tasks.initial root q) s = true)
    (bad : check m b other o target n (Tasks.initial root q) startHeap = false) :
    ¬ Safe m other o target n root q startHeap ∧
      ∀ d, ¬ Sweep.Safe m other o target d root q startHeap := by
  have no : ¬ Safe m other o target n root q startHeap := by
    intro live
    rw [needed ok source live] at bad
    contradiction
  exact ⟨no,fun _ done => no (completeWindow done)⟩

#print axioms needed
#print axioms completeWindow
#print axioms rejected
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
