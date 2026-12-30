import CooperativeCore
import DataCallRun
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {C S U E V : Type} {cur : Raw.Cursor C} {p : Program} {f : Func}
    {b : Raw.Budget} {eng : Raw.Full.Engine S U E} {cfg : Raw.Config C}
    {s : S} {d : Raw.Full.Reply S U} {n : Nat}

/-- Local data effects cannot themselves issue a task operation.
    Which instruction is being executed is determined by the cursor. -/
def Local (cur : Raw.Cursor C) (eng : Raw.Full.Engine S U E) (p : Program) (f : Func) :=
  ∀ (q : Raw.Config C) (m : S) (r : Raw.Full.Reply S U),
    Raw.Full.effectAt cur eng p f m q.live.stack = .ok r → command cur p q = .ordinary

theorem noSwitch (law : Raw.Full.Lawful eng)
    (effect : Raw.Full.effectAt cur eng p f s cfg.live.stack = .ok d) :
    d.advice.moreTasks = false ∧ d.advice.switches = false := by
  have allowed := Raw.Full.admits (c := cfg) law effect
  simp only [Raw.Full.policy] at allowed
  (repeat' split at allowed) <;> simp at allowed
  all_goals first
    | obtain ⟨_,_,h⟩ := allowed; rw [← h]; exact ⟨rfl,rfl⟩
    | rcases allowed with h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩

#print axioms noSwitch
end Makoto.S1.Cooperative.Network.Typed
