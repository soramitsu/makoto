import WindowsLaunchTapeStep

/-! Generate the complete scheduler tree directly from the typed
    execution. Each answer consumes one unit of exploration fuel. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C V S E : Type} [DecidableEq V] {cur : Raw.Cursor C} {p : Schema.Program}
    {b : Raw.Budget} {cfg : Raw.Config C} {eng : Raw.Full.Engine S V E}
    {f : Func} {s : S} {n : Nat} {out : Raw.Full.Answer C S V}

theorem fromDrive (law : Raw.Full.Lawful eng) (plain : Local cur eng p f)
    (ok : Raw.Full.drive cur eng p f b n cfg s = .success out) (c : Codes V) (idle : V) :
    let xs := supply idle out.value out.choices
    Draws.tree cur p b c xs.length (script xs) (solo 0 cfg) =
      some [leaf 0 out.value out.state.ticks xs.length] := by
  induction n generalizing cfg s out with
  | zero => contradiction
  | succ n ih =>
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d hit
    have cmd := plain cfg s d hit
    obtain ⟨alone,quiet⟩ := noSwitch (cfg := cfg) law hit
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · rename_i status absent
      have next := uniqueNext cmd alone quiet (.inl status) idle c
      rw [running c 0 idle cmd alone quiet rfl status] at next
      cases rest : Raw.Full.drive cur eng p f b n (Raw.step cur p b d.advice cfg).state
          d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have more : q.choices.isEmpty = false := by
          exact List.isEmpty_eq_false_iff.mpr (playback law plain rest c 0 idle).1
        simp only [supply,more,Bool.false_eq_true,↓reduceIte]
        exact singleStep cmd next (ih rest)
    · rename_i v status val
      split at ok <;> try contradiction
      cases ok
      have next := uniqueNext cmd alone quiet (.inr status) v c
      rw [returned c 0 v cmd alone quiet rfl status] at next
      have empty : Draws.tree cur p b c 0 (script []) (final 0 v (Raw.step cur p b d.advice cfg).state.ticks) =
          some [leaf 0 v (Raw.step cur p b d.advice cfg).state.ticks 0] := by
        rw [Draws.tree]; rfl
      exact singleStep (xs := []) cmd next empty

#print axioms fromDrive
end Makoto.S1.Cooperative.Network.Typed.LaunchTape
