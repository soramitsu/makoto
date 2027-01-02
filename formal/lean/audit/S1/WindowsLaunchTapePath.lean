import WindowsLaunchObservedRoute

/-! The typed result identifies the full scheduler state, including the
    seed. Reducing fuel below the exact length refuses the run. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C V : Type} [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {c : Codes V} {xs : List (Answer V)} {s : System C V}
    {z : Draws.Leaf C V} {alloc : Nat → Bool} {n : Nat}

theorem concrete {seed : Seed} {value : V} {ticks : Nat}
    (tree : Draws.tree cur p b c xs.length (script xs) (Explore.hide s) =
      some [leaf 0 value ticks xs.length])
    (ran : run cur p b c s xs = final seed value ticks) (alloc : Nat → Bool) (n : Nat) :
    Draws.play cur p b c xs.length (script xs) s alloc n =
      some (leaf seed value ticks xs.length) ∧
    Explore.Route cur p b c s (List.replicate xs.length 1) xs (final seed value ticks) := by
  obtain ⟨last,hit,mem⟩ := Draws.coverage tree alloc n
  have order : last.order = List.replicate xs.length 1 :=
    congrArg Draws.Leaf.order (List.mem_singleton.mp mem)
  obtain ⟨rest,bits,path⟩ := consumed hit order
  have state := path.finished.1.symm.trans ran
  have eq : last = leaf seed value ticks xs.length := by
    cases last
    simp only at rest bits state order
    simp only [leaf,state,order,bits,rest]
  rw [order,state] at path
  exact ⟨eq ▸ hit,path⟩

variable {fuel : Nat} {data : Draws.Inputs V}

theorem extend (ok : Draws.play cur p b c fuel data s alloc n = some z) (more : Nat) :
    Draws.play cur p b c (fuel + more) data s alloc n = some z := by
  induction fuel generalizing s n data z with
  | zero =>
    rw [Draws.play] at ok
    rw [Draws.play.eq_def]
    dsimp only
    cases h : s.pool.stop <;> rw [h] at ok <;> first | exact ok | contradiction
  | succ fuel ih =>
    rw [Nat.succ_add,Draws.play]
    rw [Draws.play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try exact ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok ⊢
    obtain ⟨d,hit,child,rest,rfl⟩ := ok
    exact ⟨d,hit,child,ih rest,rfl⟩

theorem tooShort (ok : Draws.play cur p b c fuel data s alloc n = some z)
    (full : z.order.length = fuel) {k : Nat} (short : k < fuel) :
    Draws.tree cur p b c k data (Explore.hide s) = none := by
  cases h : Draws.tree cur p b c k data (Explore.hide s) with
  | none => rfl
  | some zs =>
    obtain ⟨other,seen,_⟩ := Draws.coverage h alloc n
    have later := extend seen (fuel - k)
    rw [Nat.add_sub_of_le (Nat.le_of_lt short),ok] at later
    cases Option.some.inj later
    exact False.elim (Nat.not_le_of_lt short (full ▸ (Draws.play_reads seen).2.2))

#print axioms concrete
#print axioms extend
#print axioms tooShort
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
