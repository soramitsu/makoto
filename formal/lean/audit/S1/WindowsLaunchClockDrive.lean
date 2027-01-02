import WindowsLaunchClockDriveStep
import WindowsLaunchClockStep

/-! Read each clock response from the typed host history. When the
    forecast accepts those responses, the complete exploration has
    exactly one leaf with the forecast clock and reply log. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C S : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget} {q : Raw.Config C}
    {eng : Clock.Engine S} {view : S → Machine.Memory obs} {n : Nat} {m : S}
    {out : Clock.Out C S} {t u : Clock.Meter}

theorem fromDrive (compat : Clock.Compatible eng view)
    (ok : Raw.Full.drive cur eng p f b n q m = .success out)
    (c : Codes Raw.Full.Value) (idle : Raw.Full.Value)
    (approved : Clock.forecast c t (Clock.readings view cur p b q m out.choices out.history) =
      some u) :
    let rs := Clock.readings view cur p b q m out.choices out.history
    let xs := Clock.answers idle out.value rs out.choices
    Draws.tree cur p b c xs.length (script xs) (Clock.single 0 t q) =
      some [leaf 0 u out.value out.state.ticks xs.length] := by
  induction n generalizing q m out t with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i room
    have free : Raw.Full.spent cur b q = false := by simpa using room
    split at ok <;> try contradiction
    rename_i d effect
    have fact := compat.valid (q := q) effect
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := q) compat.law effect
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · rename_i status absent
      cases rest : Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice q).state
          d.data with
      | rejected => rw [rest] at ok; contradiction
      | success later =>
        rw [rest] at ok
        cases ok
        simp only [Clock.readings,Clock.forecast] at approved
        split at approved <;> try contradiction
        rename_i accept
        have next := running idle fact alone quiet free accept status
        have more : later.choices.isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (Clock.playbackWith compat rest c 0 idle t).1
        simp only [Clock.readings,Clock.answers,supply,more,Bool.false_eq_true,↓reduceIte,
          List.zipWith_cons_cons]
        exact singleStep fact.cmd next (ih rest approved)
    · rename_i v status val
      split at ok <;> try contradiction
      cases ok
      obtain ⟨other,next⟩ := returned (codes := c) (t := t) v fact alone quiet val status
      simp only [Clock.readings,other,Clock.forecast,Clock.Reading.accept,Clock.Meter.advance,
        ↓reduceIte,Option.some.injEq] at approved
      subst u
      let ticks := (Raw.step cur p b d.advice q).state.ticks
      have empty : Draws.tree cur p b c 0 (script []) (Clock.terminal 0 t v ticks) =
          some [leaf 0 t v ticks 0] := by rw [Draws.tree]; rfl
      exact singleStep (xs := []) fact.cmd next empty

#print axioms fromDrive
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
