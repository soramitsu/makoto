import WindowsWorkerHistory
import Tasks

/-! Project a sequence of registry changes onto any issued worker.
    The registry is observed at the lock boundary. A failed allocation
    takes no id. A failed CreateThread rolls back the link but consumes
    an id. Neither can overwrite an earlier worker, including one whose
    joiner has dropped the lock to wait. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

abbrev Registry (V : Type) := Tasks.Table (Row V)

inductive Change (V : Type) where
  | fail
  | skip
  | spawn (owner : Nat)
  | update (id : Nat) (a : Event V) (e : Effect V)

def advance (s : Registry V) : Registry V := {s with next := s.next + 1}

/-- The first unused id is one greater than the runtime counter. The
    root is excluded. Reservation by the worker itself is invalid. -/
inductive Commit (s : Registry V) : Change V → Registry V → Prop where
  | fail : Commit s .fail s
  | skip (room : s.next < 2^64) : Commit s .skip (advance s)
  | spawn (i) (room : s.next < 2^64) :
      Commit s (.spawn i) (s.push {owner := some i})
  | update {i a v e} (worker : 1 < i) (other : a ≠ .reserve i)
      (go : step (s.read i) a = some (v,e)) : Commit s (.update i a e) (s.put i v)

inductive Interleaving : Registry V → List (Change V) → Registry V → Prop where
  | nil (s) : Interleaving s [] s
  | cons {s t u a xs} : Commit s a t → Interleaving t xs u → Interleaving s (a::xs) u

def actions (i : Nat) : Change V → List (Event V × Effect V)
  | .update j a e => if i = j then [(a,e)] else []
  | _ => []

variable {s t : Registry V} {i owner : Nat} {xs : List (Change V)}

theorem projectWorker (old : i < s.next) (run : Interleaving s xs t) :
    i < t.next ∧ Run (s.read i) (xs.flatMap (actions i)) (t.read i) := by
  induction run with
  | nil => exact ⟨old,.nil _⟩
  | @cons s m t a xs event _ ih =>
    have after : i < m.next := by
      cases event
      · exact old
      · exact Nat.lt_succ_of_lt old
      · exact Nat.lt_succ_of_lt old
      · exact old
    obtain ⟨bound,steps⟩ := ih after
    refine ⟨bound,?_⟩
    cases event with
    | fail | skip => exact steps
    | spawn j _ =>
      simp only [Tasks.Table.push,Tasks.Table.put,if_neg (Nat.ne_of_lt old)] at steps
      exact steps
    | @update j a v e _ _ go =>
      by_cases eq : i = j
      · subst j
        simp only [Tasks.Table.put,if_true] at steps
        simpa [actions] using Run.cons go steps
      · simpa [actions,Tasks.Table.put,eq] using steps

/-- An earlier slot cannot reappear once cleared. This also applies to
    the hole left when Windows refused to start a thread. -/
theorem absent (old : i < s.next) (missing : s.read i = none)
    (run : Interleaving s xs t) :
    t.read i = none ∧ xs.flatMap (actions i) = [] := by
  have steps := (projectWorker old run).2
  rw [missing] at steps
  generalize xs.flatMap (actions i) = trace at steps ⊢
  generalize t.read i = out at steps ⊢
  cases steps with
  | nil => exact ⟨rfl,rfl⟩
  | cons go _ => contradiction

theorem failedThread (run : Interleaving (advance s) xs t) (unused : s.read s.next = none) :
    t.read s.next = none ∧ xs.flatMap (actions s.next) = [] :=
  absent (s := advance s) (Nat.lt_succ_self _) unused run

/-- After a successful spawn, other workers may reserve or retire their
    own results, spawn more workers or fail. No bound on their count or
    order is needed for the projected history. -/
theorem issued (run : Interleaving (s.push {owner := some owner}) xs t) :
    Run (some {owner := some owner}) (xs.flatMap (actions s.next)) (t.read s.next) := by
  have trace := (projectWorker (i := s.next) (Nat.lt_succ_self _) run).2
  simpa [Tasks.Table.push,Tasks.Table.put] using trace

theorem removedWorker (run : Interleaving (s.push {owner := some owner}) xs t)
    (removedSlot : t.read s.next = none) :
    Settled owner (xs.flatMap (actions s.next)) := by
  have trace := issued run
  rw [removedSlot] at trace
  exact reaped trace

#print axioms projectWorker
#print axioms absent
#print axioms failedThread
#print axioms issued
#print axioms removedWorker
end Makoto.S1.Cooperative.Lifecycle.Windows
