import HostFuelStacks

namespace Makoto.S1.Cooperative.Network.Registry.Fuel
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {c : Codes V} {i n : Nat}
    {h k : Cells.Store V} {xs : List Nat} {v : V}

variable {C : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Answer V} {e : Raw.Event C} {op : Op} {x : System C V}

def Account (b : Raw.Budget) (x : System C V) (turns : Nat) :=
  x.pool.spent ≤ b.steps ∧ x.pool.next ≤ x.pool.spent + 2 ∧
    ∀ k, mass x.stack k + turns ≤ 8 * x.pool.spent + 2

variable [DecidableEq V]

theorem accountCommit
    (ok : Account b x n) (seen : x.stack x.pool.current.id = some cfg)
    (cmd : command cur p cfg = op)
    (ran : Raw.step cur p b (advise x.pool a op) {cfg with ticks := x.pool.spent} = e)
    (live : (commit cur p c x a op e).pool.stop = .live) :
    Account b (commit cur p c x a op e) (n+1) := by
  let s := {x.pool with spent := e.state.ticks}
  let out := transit c s a op e.status e.mark
  have alive : out.stop = .live := live
  have spent : out.spent = e.state.ticks := transitSpent _ _ _ _ _ _
  obtain ⟨lo,hi,_,paid,drop⟩ := estimate ran (liveStatus alive) ok.1
  change x.pool.spent ≤ e.state.ticks at lo
  change meter e.state + 1 ≤ meter cfg + 6 * (e.state.ticks - x.pool.spent) at drop
  have charge : (∃ i, op = .spawn i) → 1 ≤ e.state.ticks - x.pool.spent := by
    intro spawn
    have h : e.state.ticks = x.pool.spent + 1 := paid (.inr (cmd.symm ▸ spawn))
    omega
  change out.spent ≤ b.steps ∧ out.next ≤ out.spent + 2 ∧
    ∀ k, mass (stacks cur p x op out e) k + (n+1) ≤ 8 * out.spent + 2
  rw [spent]
  refine ⟨hi,?_,?_⟩
  · have next : out.next = x.pool.next ∨
        (out.next = x.pool.next + 1 ∧ ∃ i, op = .spawn i) :=
      transitNext c s a op e.status e.mark
    have prior := ok.2.1
    rcases next with same | ⟨one,spawn⟩
    · omega
    · have := charge spawn
      omega
  · intro k
    have reserve : ∀ m, mass x.stack m ≤ 8*x.pool.spent + 2 - n := by
      intro m
      have := ok.2.2 m
      omega
    have prior := ok.2.2 0
    have := stackWork (cur := cur) (p := p) (out := out) seen drop charge reserve k
    omega

theorem accountTick (ok : Account b x n) (active : x.pool.stop = .live)
    (live : (tick cur p b c x a).pool.stop = .live) :
    Account b (tick cur p b c x a) (n+1) := by
  unfold tick at live ⊢
  rw [active] at live ⊢
  cases seen : x.stack x.pool.current.id with
  | none => rw [seen] at live; contradiction
  | some cfg =>
    rw [seen] at live
    exact accountCommit ok seen rfl rfl live

#print axioms accountCommit
#print axioms accountTick
end Makoto.S1.Cooperative.Network.Registry.Fuel
