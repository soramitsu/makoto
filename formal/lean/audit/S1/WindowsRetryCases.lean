import WindowsRetryBehavior
import GateFixedCases

/-! Arbitrarily long finite retries and infinite waiting are both
    possible for the same checked Core. The chosen responses after the
    first successful nonzero write have no effect on termination. -/
namespace Makoto.S1.WindowsSource.Launch.Retry
open Schema Raw.Full HostLive HostReserve HostReserve.Bridge
open GateRaw GateRaw.Entry GateRaw.Entry.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6100000

variable {bs : List UInt8} {p : Schema.Program} {h : Func}
    {obs : Obs} {world : World} {tape : Machine.Tape obs}
    {ctl : Raw.Config Raw.Window} {next steps fuel : Nat} {o : HostBox.Oracle}

def Outcomes (bs : List UInt8) (h : Func) :=
  ∀ (obs : Obs) (w : World),
    Waiting bs w (errors obs) ∧
    (∃ t : Machine.Tape obs,
      (∀ i, (t i (GateLive.site GateLoop.initial.buf)).val = GateLoop.zeroReply) ∧
      Waiting bs w t) ∧
    ∀ (n : Nat) (tail : Machine.Tape obs), ∃ (t : Machine.Tape obs) (bound : Nat),
      samples GateLoop.initial t (List.replicate n GateLoop.zeroReply ++ [⟨0,[255]⟩]) ∧
      ∀ s k, bound ≤ s → bound ≤ k → ∀ i o,
        Paid bs h (request w t i o s k) (GateLive.charge w (n+1)) tail

theorem outcomes (behavior : ∀ (v : Obs) w (rs : Machine.Tape v), Behavior bs h w rs) :
    Outcomes bs h := by
  intro v w
  obtain ⟨zeros,repeated,miss⟩ := allZeros v
  refine ⟨(behavior v w _).noHit (alwaysError v),⟨_,repeated,(behavior v w zeros).noHit miss⟩,?_⟩
  intro n tail
  obtain ⟨t,path,suffix,_⟩ := delayed n tail
  obtain ⟨_,_,bound,paid⟩ := (behavior v w t).eventual _ _ _ path
    (GateLoop.zeroThenSuccess v GateLive.inputs n []).2
  refine ⟨t,bound,path,?_⟩
  intro s k time fuel i oracle
  simpa only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
    Nat.zero_add,suffix] using paid s k time fuel i oracle

theorem noTotal (behavior : ∀ (v : Obs) w (rs : Machine.Tape v), Behavior bs h w rs)
    (v : Obs) (w : World) (i : Nat) (oracle : HostBox.Oracle) :
    ¬ ∀ t : Machine.Tape v, Executes bs w t i oracle := by
  intro all
  exact alwaysError v (((behavior v w _).success i oracle).mp (all (errors v)))

#print axioms outcomes
#print axioms noTotal
end Makoto.S1.WindowsSource.Launch.Retry
