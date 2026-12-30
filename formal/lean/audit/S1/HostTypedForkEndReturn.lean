import HostTypedForkEndFrame

/-! Ordinary execution after the join finishes at the outer caller, with
    no outstanding unlock or suspended control frame. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {f : Func}
    {cfg mid last start : Raw.Config Raw.Window} {s t m : Calls.State}
    {tr : Spawn.Transfer} {h : Rejoin.Handle} {i n k j fid dst : Nat}
    {store : Store} {args : List Raw.Full.Value} {seed : Seed}
    {input : Calls.Oracle} {out worker : Calls.Good}


private theorem outerStep {a : Raw.Advice}
    (ok : (Raw.step Raw.machine p b a cfg).status = .returned) :
    (Raw.step Raw.machine p b a cfg).state.saved = [] ∧
    (Raw.step Raw.machine p b a cfg).state.live.unlock = cfg.live.unlock := by
  unfold Raw.step at ok ⊢
  cases stack : cfg.live.stack with
  | nil => simp [stack,Raw.dispatch,Raw.stop] at ok
  | cons h t =>
    rw [stack] at ok
    cases h with
    | loop l phase first =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] at ok <;>
        (repeat' split at ok) <;> contradiction
    | block w =>
      simp only [Raw.dispatch,Raw.fetch] at ok ⊢
      split at ok <;> try contradiction
      rename_i stmt after found
      split at ok <;> try contradiction
      rename_i quiet
      split at ok <;> try contradiction
      rename_i room
      rw [if_neg quiet,if_neg room]
      cases op : Raw.plan p a stmt <;> simp only [op,Raw.act,Raw.stop,Raw.moving] at ok <;>
        try contradiction
      all_goals
        (repeat' split at ok) <;> try contradiction
      all_goals
        rename_i last
        simp [Raw.act,last]

theorem outer (sync : Calls.Synced b cfg s)
    (ok : drive Raw.machine Calls.engine p f b n cfg s = .success out) :
    out.state.saved = [] ∧ out.state.live.unlock = false ∧ out.state.ticks ≤ b.steps := by
  induction n generalizing cfg s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effect
    split at ok <;> try contradiction
    rename_i shape
    split at ok <;> try contradiction
    · rename_i running none
      cases rest : drive Raw.machine Calls.engine p f b n
          (Raw.step Raw.machine p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        have prior := ih (Calls.synced sync ⟨effect,shape,running,none⟩) rest
        exact prior
    · rename_i returned _
      split at ok <;> try contradiction
      cases ok
      obtain ⟨saved,clear⟩ := outerStep returned
      exact ⟨saved,clear.trans sync.2.2.1,Declined.returned returned⟩

#print axioms outer
end Makoto.S1.Cooperative.Network.Typed.Fork
