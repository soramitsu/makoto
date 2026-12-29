import HostCellRaceEnd

/-! At the worker boundary the parent has at most one local
    continuation. Account for either order of execution and rule out
    a third live task. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {m : Mutex.Machine} {a : Table} {x y : Start} {n : Nat}

def Picks (m : Mutex.Machine) (a : Table) (i : Nat) (v : State) :=
  ∀ out, Chosen m a i out ↔ out = v

theorem pair {v w : State} (h : Choices.Pair a x y)
    (first : Picks m a 1 v) (second : Picks m a 2 w)
    (left : Ends m n v) (right : Ends m n w) : Ends m (n+1) (.running a) := by
  obtain ⟨_,_,slot,fired⟩ := (first v).mpr rfl
  refine .progress ⟨v,.schedule slot fired⟩ ?_
  intro out move
  cases move with
  | @schedule _ i t q _ live fire =>
    by_cases one : i = 1
    · subst i
      rwa [(first out).mp ⟨t,q,live,fire⟩]
    by_cases two : i = 2
    · subst i
      rwa [(second out).mp ⟨t,q,live,fire⟩]
    rw [h.vacant i one two] at live
    contradiction

theorem advance {z : Start} (h : Choices.Pair a x y)
    (go : m.dispatch x = .next z) : Picks m a 1 (.running (a.resume 1 10 z)) := by
  intro out
  constructor
  · rintro ⟨_,_,slot,fire⟩
    cases Option.some.inj (slot.symm.trans h.parent)
    rw [go] at fire
    cases fire
    rfl
  · rintro rfl
    exact ⟨10,x,h.parent,by rw [go]; exact .next⟩

theorem spentParent (h : Choices.Pair a x y)
    (go : m.dispatch x = .fault .limit) : Picks m a 1 (.fault .limit) := by
  intro out
  constructor
  · rintro ⟨_,_,slot,fire⟩
    cases Option.some.inj (slot.symm.trans h.parent)
    rw [go] at fire
    cases fire
    rfl
  · rintro rfl
    exact ⟨10,x,h.parent,by rw [go]; exact .fault⟩

theorem exchange (a : Table) (x y : Start) :
    (a.resume 1 10 x).resume 2 14 y = (a.resume 2 14 y).resume 1 10 x := by
  simp only [Tasks.Pool.resume,Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq,true_and,and_true]
  funext i
  by_cases eq : i = 1 <;> simp [eq]

def LastTwo (m : Mutex.Machine) (a : Table) (v : Start) :=
  Picks m a 2 (.running (a.resume 2 14 v)) ∧ Picks m (a.resume 2 14 v) 2 (.fault .limit)

theorem late {v : Start} (h : Choices.Pair a x y) (stop : m.dispatch x = .fault .limit)
    (actions : LastTwo m a v) : Ends m 2 (.running a) :=
  pair h (spentParent h stop) actions.1 .limit
    (pair (h.right v) (spentParent (h.right v) stop) actions.2 .limit .limit)

theorem early {z v : Start} (h : Choices.Pair a x y)
    (next : m.dispatch x = .next z) (stop : m.dispatch z = .fault .limit)
    (actions : LastTwo m a v) (after : LastTwo m (a.resume 1 10 z) v) :
    Ends m 3 (.running a) := by
  have right := late (h.left z) stop after
  refine pair h (advance h next) actions.1 right ?_
  refine pair (h.right v) (advance (h.right v) next) actions.2 ?_ .limit
  rw [← exchange]
  have before := (h.left z).right v
  exact pair before (spentParent before stop) after.2 .limit .limit

#print axioms early

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
