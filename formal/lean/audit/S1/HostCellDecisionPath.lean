import HostCellChoicesProgram

/-! A finite schedule records each actual task selection even on a
    fault or an exit. A maximal path cannot stop at a running pool if
    any task has a transition. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 3600000

def At (m : Mutex.Machine) (x : State) (i : Nat) (y : State) :=
  ∃ a, x = .running a ∧ Chosen m a i y

def Run (m : Mutex.Machine) (path : Nat → State) (ids : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → At m (path i) (ids i) (path (i+1))

def Stopped (m : Mutex.Machine) (x : State) := ∀ y, ¬ Tasks.Step m x y

variable {m : Mutex.Machine} {x y : State} {path : Nat → State} {ids : Nat → Nat}
    {n i k : Nat} {r : Table}

theorem At.move (h : At m x i y) : Tasks.Step m x y := by
  obtain ⟨a,rfl,_,_,live,fire⟩ := h
  exact .schedule live fire

theorem At.task (h : At m x i y) (eq : x = .running r) : Chosen m r i y := by
  obtain ⟨a,found,chosen⟩ := h
  rw [eq] at found
  cases found
  exact chosen

theorem scheduled (h : Tasks.Reachable m x y) :
    ∃ n path ids, path 0 = x ∧ Run m path ids n ∧ path n = y := by
  induction h with
  | refl => exact ⟨0,fun _ => x,fun _ => 0,rfl,fun i hi => by omega,rfl⟩
  | @step a b _ move ih =>
    obtain ⟨n,path,ids,beg,run,last⟩ := ih
    have actual : ∃ j, At m a j b := by
      cases move with
      | schedule live fire => exact ⟨_,_,rfl,_,_,live,fire⟩
    obtain ⟨j,event⟩ := actual
    refine ⟨n+1,fun i => if i ≤ n then path i else b,fun i => if i < n then ids i else j,
      by simp [beg],?_,by simp [show ¬ n+1 ≤ n by omega]⟩
    intro i hi
    by_cases lt : i < n
    · simpa only [if_pos (show i ≤ n by omega),if_pos (show i+1 ≤ n by omega),if_pos lt]
        using run i lt
    · have eq : i = n := by omega
      subst i
      simpa [last,show ¬ n+1 ≤ n by omega] using event

theorem Run.reachable (run : Run m path ids n) (bound : k ≤ n) :
    Tasks.Reachable m (path 0) (path k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact .step (ih (by omega)) (run k bound).move

theorem Run.exact (run : Run m path ids n) (bound : i ≤ n) (stop : Stopped m (path i)) :
    i = n := by
  apply Classical.byContradiction
  intro ne
  exact stop _ (run i (by omega)).move

theorem Stopped.before (last : Stopped m (path n)) (bound : i ≤ n)
    (eq : path i = x) (enabled : ∃ y, Tasks.Step m x y) : i < n := by
  obtain ⟨y,step⟩ := enabled
  apply Classical.byContradiction
  intro large
  have same : i = n := by omega
  rw [← eq,same] at step
  exact last _ step

/-- A maximal schedule includes every compulsory action. This requires
    no lower bound on its length and no fairness hypothesis. -/
theorem follows (h : Forced m r k x) (run : Run m path ids n)
    (beg : path 0 = .running r) (last : Stopped m (path n)) : k ≤ n ∧ path k = x := by
  induction h with
  | start => exact ⟨Nat.zero_le _,beg⟩
  | @step j a t _ unique ih =>
    have lt := last.before ih.1 ih.2 ⟨t,(unique t).mpr rfl⟩
    have move := (run j lt).move
    rw [ih.2] at move
    exact ⟨lt,(unique _).mp move⟩

theorem exit (run : Run m path ids n) (beg : path 0 = .running r)
    (last : Stopped m (path n)) {v : Raw.Full.Value} (h : Forced m r k (.exit v)) :
    n = k ∧ path n = .exit v := by
  obtain ⟨le,eq⟩ := follows h run beg last
  have final : Stopped m (path k) := by rw [eq]; intro y move; cases move
  obtain rfl := run.exact le final
  exact ⟨rfl,eq⟩

#print axioms scheduled
#print axioms Run.reachable
#print axioms follows
#print axioms exit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
