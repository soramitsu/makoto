import WindowsLaunchClockDriveStep
import WindowsLaunchTapePath

/-! Recover the exact seeded state, including its final clock and log,
    from the tree and typed replay. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {c : Codes Raw.Full.Value} {xs : List (Answer Raw.Full.Value)}
    {s : System C Raw.Full.Value}

theorem concrete {seed : Seed} {u : Clock.Meter} {value : Raw.Full.Value} {ticks : Nat}
    (tree : Draws.tree cur p b c xs.length (script xs) (Explore.hide s) =
      some [leaf 0 u value ticks xs.length])
    (ran : run cur p b c s xs = Clock.terminal seed u value ticks) (alloc : Nat → Bool) (n : Nat) :
    Draws.play cur p b c xs.length (script xs) s alloc n =
      some (leaf seed u value ticks xs.length) ∧
    Explore.Route cur p b c s (List.replicate xs.length 1) xs (Clock.terminal seed u value ticks) := by
  obtain ⟨last,hit,mem⟩ := Draws.coverage tree alloc n
  have order : last.order = List.replicate xs.length 1 :=
    congrArg Draws.Leaf.order (List.mem_singleton.mp mem)
  obtain ⟨rest,bits,path⟩ := consumed hit order
  have state := path.finished.1.symm.trans ran
  have eq : last = leaf seed u value ticks xs.length := by
    cases last
    simp only at rest bits state order
    simp only [leaf,state,order,bits,rest]
  rw [order,state] at path
  exact ⟨eq ▸ hit,path⟩

#print axioms concrete
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
