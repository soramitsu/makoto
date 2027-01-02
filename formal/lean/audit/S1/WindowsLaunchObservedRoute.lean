import WindowsLaunchTape

/-! On a trace of task 1 of exactly the supplied length, recover every
    answer in order and prove the absence of residual scripts on all
    tasks. No restriction on the kind of host call is needed. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V}
    {a : Answer V} {xs : List (Answer V)} {d : Draws.Choice V} {bit : Bool}

theorem selected (head : s.pool.current.id = 1)
    (ok : Draws.pick cur p s (script (a::xs)) bit = some d) :
    d = ⟨a,script xs,none⟩ := by
  have hit := (Draws.picked ok).1
  unfold Draws.choices at hit
  dsimp only at hit
  rw [head,show script (a::xs) 1 = .step a (xs.foldr Draws.Script.step .done) from
    by simp [script]] at hit
  split at hit
  · contradiction
  cases h : Draws.forks cur p s <;> rw [h] at hit
  · simpa only [List.mem_singleton,advance] using hit
  contradiction

variable [DecidableEq V] {b : Raw.Budget} {c : Codes V} {z : Draws.Leaf C V}
    {alloc : Nat → Bool} {n : Nat}

theorem consumed
    (ok : Draws.play cur p b c xs.length (script xs) s alloc n = some z)
    (order : z.order = List.replicate xs.length 1) :
    z.rest = script [] ∧ z.bits = [] ∧ Explore.Route cur p b c s z.order xs z.state := by
  induction xs generalizing s n z with
  | nil =>
    rw [List.length_nil,Draws.play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    cases Option.some.inj ok
    exact ⟨rfl,rfl,.done h⟩
  | cons a xs ih =>
    rw [List.length_cons,Draws.play] at ok
    cases h : s.pool.stop <;> rw [h] at ok <;> try contradiction
    case returned =>
      cases Option.some.inj ok
      simp [List.replicate_succ] at order
    case live =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.map_eq_some_iff] at ok
      obtain ⟨d,hit,child,ran,rfl⟩ := ok
      simp only [Draws.prepend,List.length_cons,List.replicate_succ,List.cons.injEq] at order
      cases selected order.1 hit
      obtain ⟨rest,bits,route⟩ := ih ran order.2
      exact ⟨rest,bits,.step h route⟩

#print axioms selected
#print axioms consumed
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
