import WindowsLaunchClockCheck
import WindowsLaunchClockConcrete
import WindowsLaunchClockDrive

/-! Replay every actual reply, including steady readings and sleep
    statuses. A failure to forecast the wake does not justify a run. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostBox.Obs} {req : HostBox.Request obs} {out : Result obs}
    {bs : List UInt8} {depth : Nat} {codes : Codes Raw.Full.Value} {p : Schema.Program}
    {rs : List Clock.Reading} {u : Clock.Meter}

def Exact (p : Schema.Program) (req : HostBox.Request obs) (codes : Codes Raw.Full.Value)
    (out : Result obs) (rs : List Clock.Reading) (u : Clock.Meter) :=
  let xs := Clock.answers unit out.value rs out.choices
  Draws.tree Raw.machine p req.budget codes xs.length (script xs)
      (initial Raw.machine p req.fid 0) = some [leaf 0 u out.value out.state.ticks xs.length] ∧
    (∀ k, k < xs.length → Draws.tree Raw.machine p req.budget codes k (script xs)
      (initial Raw.machine p req.fid 0) = none) ∧
    ∀ (seed : Seed) (alloc : Nat → Bool) n,
      Draws.play Raw.machine p req.budget codes xs.length (script xs)
        (initial Raw.machine p req.fid seed) alloc n =
          some (leaf seed u out.value out.state.ticks xs.length) ∧
      Draws.play Raw.source p req.budget codes xs.length (script xs)
        (initial Raw.source p req.fid seed) alloc n =
          some (leaf seed u out.value out.state.ticks xs.length) ∧
      Explore.Route Raw.machine p req.budget codes (initial Raw.machine p req.fid seed)
        (List.replicate xs.length 1) xs (Clock.terminal seed u out.value out.state.ticks) ∧
      Explore.Route Raw.source p req.budget codes (initial Raw.source p req.fid seed)
        (List.replicate xs.length 1) xs (Clock.terminal seed u out.value out.state.ticks)

theorem fromEntry (ran : HostReserve.enter p req = .success out)
    (read : Clock.transcript p req out = some rs) (approved : Clock.forecast codes {} rs = some u) :
    Exact p req codes out rs u := by
  obtain ⟨g,q,m,index,hit,init,done⟩ := reserveOpened ran
  simp only [Clock.transcript,index,hit,init,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,Option.some.injEq] at read
  subst rs
  have tree := fromDrive (Clock.allocating obs req.oracle) done codes unit approved
  have startAt (seed : Seed) :
      Clock.single seed {} q = initial Raw.machine p req.fid seed := by
    rw [start seed hit]
    rfl
  rw [startAt] at tree
  have played (seed : Seed) (alloc : Nat → Bool) (n : Nat) :=
    let actual := (Clock.reservePlayback done codes seed unit {}).2.2.2 u approved
    concrete tree (by rw [startAt] at actual; exact actual) alloc n

  refine ⟨tree,?_,?_⟩
  · intro k short
    exact tooShort (played 0 (fun _ => false) 0).1 (by simp [leaf]) short
  intro seed alloc n
  obtain ⟨machine,route⟩ := played seed alloc n
  have source := Draws.sourcePlay machine
  have model := route.source
  rw [Network.start] at source model
  exact ⟨machine,source,route,model⟩

#print axioms fromEntry
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
