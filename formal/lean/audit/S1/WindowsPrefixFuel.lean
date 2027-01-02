import WindowsPrefixDrive

/-! At most one byte read can complete per unit of drive fuel.
    The resulting bound also covers calls nested inside that drive. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {s : Calls.State} {cfg : Raw.Config Raw.Window}
    {b : Raw.Budget} {fuel : Nat} {w : Calls.Good}

theorem driveBound
    (ok : Raw.Full.drive Raw.machine Calls.engine p f b fuel cfg s = .success w) :
    reads p b cfg w.choices ≤ fuel := by
  induction fuel generalizing cfg s w with
  | zero => contradiction
  | succ n ih =>
    have one : debit p cfg.live.stack ≤ 1 := by
      unfold debit
      split
      · split
        · unfold charge
          split
          · split <;> decide
          · decide
        · decide
      · decide
    rw [Raw.Full.drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effect
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · cases rest : Raw.Full.drive Raw.machine Calls.engine p f b n
          (Raw.step Raw.machine p b d.advice cfg).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q =>
        rw [rest] at ok
        cases ok
        simp only [reads]
        have later := ih rest
        omega
    · split at ok <;> try contradiction
      cases ok
      simp only [reads,Nat.add_zero]
      omega

theorem enterBound {fid : Nat} {args : List Raw.Full.Value} {old : Calls.Oracle}
    (ok : Calls.enter p fid args b fuel old = .success w) :
    startReads p fid b w ≤ fuel := by
  unfold Calls.enter at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i f cfg fn init
  split at ok <;> try contradiction
  simp only [startReads,init]
  exact driveBound ok

#print axioms driveBound
#print axioms enterBound
end Makoto.S1.Cooperative.Network.Typed.Fork.Prefix
