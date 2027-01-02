import WindowsPrefixFork

/-! A refused spawn passes the original stream to the fallback.
    The protected path before the switch has length zero. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def deniedReads (p : Schema.Program) (b : Raw.Budget) (r : Invocation.Denial) : Nat :=
  reads p b (Declined.next Raw.machine p b r.branch) r.out.choices

variable {p : Schema.Program} {b : Raw.Budget} {x : System Raw.Window Raw.Full.Value}
    {s : Calls.State} {r : Invocation.Denial} {fuel : Nat}

theorem declinedInput (ok : Declined.check Raw.machine p b x s false 0 fuel = some r)
    {i : Calls.Oracle} (same : Agree (deniedReads p b r) s.input i) :
    ∃ (d : Calls.Oracle) (l : List Calls.State),
      Declined.check Raw.machine p b x {s with input := i} false 0 fuel =
        some {r with
          before := {r.before with input := i}
          capture := Stdin.transferInput r.capture i
          out := replace r.out d l} := by
  obtain ⟨caller,path,done⟩ := Declined.verified ok
  have old : r.before.input = s.input := by
    have front := path.early
    simp only [Protected,guarded,Floor.scan] at front
    split at front <;> try contradiction
    rw [← (Prod.mk.inj (Option.some.inj front)).2]
    exact (Spawn.declined (Spawn.checked path.read).toCaptured).2.2.1
  rw [← old] at same
  obtain ⟨_,l,run⟩ := driveInput done same
  refine ⟨drop (deniedReads p b r) i,l,?_⟩
  unfold Declined.check
  rw [path.live]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟩,path.room,⟨⟩,.inl trivial,r.caller,caller,r.start,path.atFork,
    Stdin.transferInput r.capture i,Stdin.siteInput path.read i,
    (r.branch,{r.before with input := i}),Stdin.guardedInput path.early i,
    r.slot,path.choice,⟨⟩,path.fits,?_⟩
  dsimp only
  rw [run]
  rfl

#print axioms declinedInput
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
