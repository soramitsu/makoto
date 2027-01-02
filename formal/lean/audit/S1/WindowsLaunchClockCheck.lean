import WindowsLaunchThreshold

/-! Check the original reservation call and its host clock replies.
    The scheduler tree and the answer sequence are consequences of
    the run, with no user-supplied schedule or list of readings. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostBox.Obs} {req : HostBox.Request obs} {out : Result obs}
    {bs : List UInt8} {depth : Nat} {codes : Codes Raw.Full.Value} {p : Schema.Program}
    {rs : List Clock.Reading} {u : Clock.Meter}

def check (bs : List UInt8) (depth : Nat) (codes : Codes Raw.Full.Value)
    (req : HostBox.Request obs) :
    Option (Schema.Program × Result obs × List Clock.Reading × Clock.Meter) := do
  let p ← Registry.check bs depth req.fid
  let .success out := HostReserve.enter p req | none
  let rs ← Clock.transcript p req out
  let u ← Clock.forecast codes {} rs
  return (p,out,rs,u)

theorem checked : check bs depth codes req = some (p,out,rs,u) ↔
    Registry.check bs depth req.fid = some p ∧ HostReserve.enter p req = .success out ∧
      Clock.transcript p req out = some rs ∧ Clock.forecast codes {} rs = some u := by
  unfold check
  cases scan : Registry.check bs depth req.fid with
  | none => simp
  | some q =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases run : HostReserve.enter q req with
    | rejected =>
      simp only [Option.some.injEq]
      exact ⟨nofun, fun ⟨rfl,h,_⟩ => by rw [run] at h; contradiction⟩
    | success w =>
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rs,made,u,pass,rfl,rfl,rfl,rfl⟩
        exact ⟨rfl,run,made,pass⟩
      rintro ⟨rfl,h,made,pass⟩
      rw [run] at h
      cases h
      exact ⟨rs,made,u,pass,rfl,rfl,rfl,rfl⟩

#print axioms checked
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
