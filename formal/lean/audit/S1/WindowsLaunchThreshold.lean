import WindowsLaunchObservedRuns
import WindowsLaunchTapePath

/-! The exact threshold is the number of answers, which can differ
    from the elapsed tick count. This holds even when the executable
    check was needed because the program declares a timer. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {V C : Type} [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {xs : List (Answer V)}
    {s : System C V} {z : Draws.Leaf C V} {alloc : Nat → Bool} {n : Nat}

theorem threshold (ok : Draws.play cur p b c xs.length (script xs) s alloc n = some z)
    (order : z.order = List.replicate xs.length 1) (k : Nat) :
    Draws.play cur p b c k (script xs) s alloc n =
      if xs.length ≤ k then some z else none := by
  split
  · rename_i enough
    have extra := extend ok (k-xs.length)
    rw [Nat.add_sub_of_le enough] at extra
    exact extra
  rename_i short
  cases h : Draws.play cur p b c k (script xs) s alloc n with
  | none => rfl
  | some v =>
    have more := extend h (xs.length-k)
    rw [Nat.add_sub_of_le (Nat.le_of_not_ge short),ok] at more
    cases Option.some.inj more
    have length := (Draws.play_reads h).2.2
    rw [order,List.length_replicate] at length
    exact False.elim (short length)

variable {obs : HostBox.Obs} {req : HostBox.Request obs} {out : Result obs}
    {bs : List UInt8} {depth : Nat} {codes : Codes Raw.Full.Value}

theorem bothThresholds (ok : check bs depth codes req = some (p,out))
    (seed : Seed) (alloc : Nat → Bool) (n : Nat) :
    let xs := answers out
    ∃ w, Runs Raw.machine p req codes out seed alloc n w ∧
      Runs Raw.source p req codes out seed alloc n (Draws.sourceLeaf Raw.machine w) ∧
      ∀ k, Draws.play Raw.machine p req.budget codes k (script xs)
          (initial Raw.machine p req.fid seed) alloc n =
          (if xs.length ≤ k then some w else none) ∧
        Draws.play Raw.source p req.budget codes k (script xs)
          (initial Raw.source p req.fid seed) alloc n =
          (if xs.length ≤ k then some (Draws.sourceLeaf Raw.machine w) else none) := by
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := accepted ok
  obtain ⟨w,_,machine,source⟩ := all seed alloc n
  exact ⟨w,machine,source,fun k => ⟨threshold machine.1 machine.2.1.2.2.1 k,
    threshold source.1 source.2.1.2.2.1 k⟩⟩

#print axioms threshold
#print axioms bothThresholds
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
