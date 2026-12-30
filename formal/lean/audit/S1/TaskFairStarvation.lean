import TaskFairSchedule

/-! A lawful infinite schedule can still starve the worker. -/
namespace Makoto.S1.Tasks.Fair
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {initial : State Q V F} {r t : Pool Q V} {i j n : Nat}

def loop : Machine Nat Nat Nat := ⟨Action.next, fun _ => Nat.add⟩

def pair : Pool Nat Nat :=
  ⟨(Table.empty.push (.live 0 1)).push (.live 0 2),Table.empty⟩

theorem starvation :
    Schedule loop pair (fun _ => pair) (fun _ => 1) ∧
    ¬ WeaklyFair loop (fun _ => pair) (fun _ => 1) := by
  have same : pair.resume 1 0 1 = pair := by
    have read : (pair.resume 1 0 1).tasks.read = pair.tasks.read := by
      funext k
      by_cases h : k = 1
      · subst k; rfl
      · simp [Pool.resume,Table.put,h]
    exact congrArg (fun f => Pool.mk (Table.mk pair.tasks.next f) pair.cells) read
  constructor
  · refine ⟨rfl,fun _ => ⟨0,1,rfl,?_⟩⟩
    exact show Fire loop pair 1 0 (.next 1) (.running pair) from
      (congrArg State.running same) ▸ (Fire.next (m := loop) (r := pair) (i := 1) (tag := 0) (q := 1))
  · intro fair
    obtain ⟨_,_,bad⟩ := fair 2 0 (fun _ _ => ⟨0,2,_,rfl,Fire.next⟩)
    exact (by decide : (1 : Nat) ≠ 2) bad

#print axioms starvation
end Makoto.S1.Tasks.Fair
