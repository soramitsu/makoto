import HostLockCleared

namespace Makoto.S1.Cooperative.Network.Registry.LockStack
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

open Simulation

def Covered (x : System C V) :=
  ∀ y, x.stack x.pool.current.id = some y → x.pool.locks.length ≤ pending y

variable [DecidableEq V]

theorem coveringStep (before : Covered x) (atStack : x.stack x.pool.current.id = some cfg)
    (valid : Balanced (pending cfg) op e)
    (live : (commit cur p c x a op e).pool.stop = .live) :
    Covered (commit cur p c x a op e) := by
  let s := {x.pool with spent := e.state.ticks}
  let out := transit c s a op e.status e.mark
  change out.stop = .live at live
  intro q seen
  change out.locks.length ≤ pending q
  by_cases plain : e.status = .running
  · have run : out = effect c s a op := by simp [out,plain,transit]
    rw [run] at live
    obtain ⟨same,pushed⟩ := effectKeeps live
    have current : out.current.id = x.pool.current.id := by rw [run]; exact same
    change stacks cur p x op out e out.current.id = some q at seen
    simp only [current,stacks,plain,↓reduceIte] at seen
    have eq : e.state = q := by simpa using seen
    rw [← eq,run,pushed,valid plain]
    exact Nat.add_le_add_right (before _ atStack) _
  · have empty : out.locks = [] := clean (e := e) plain live
    rw [empty,List.length_nil]
    exact Nat.zero_le _

theorem coveringTick (before : Covered x) (ready : Tracked cur p x)
    (active : x.pool.stop = .live)
    (live : (tick cur p b c x a).pool.stop = .live) :
    Covered (tick cur p b c x a) := by
  cases hit : x.stack x.pool.current.id with
  | none => simp [tick,active,hit,invalid] at live
  | some q =>
    have eq : tick cur p b c x a =
        commit cur p c x a (command cur p q) (event cur p b x.pool a q) := by
      simp only [tick,active,hit,event]
    rw [eq] at live ⊢
    exact coveringStep before hit (exactTick (ready _ _ hit) b _ _) live

#print axioms coveringStep
#print axioms coveringTick
end Makoto.S1.Cooperative.Network.Registry.LockStack
