import HostPrefixReturn
import HostPrefixCheck

/-! The two actual instructions of the fixed-width host caller. The
    precondition below ranges over all contract-admitted outcomes, with
    exact caller store, unchanged world, and no restriction on the tail. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive HostLive.Machine
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {p : Schema.Program} {f g : Func} {key message domain out : Host.Bytes}
  {obs : Obs} {w : Effects.World} {Q : Machine.Goal Raw.Block} {r : Host.Reply}

private theorem returns (h : Signature p f g) (ok : Legal key message domain out)
    (admit : Host.Admitted obs (requestAt key message domain out) (initial out) r) :
    let bs := (result key message domain out r).buf
    WP Raw.source p f obs budget 1 second (updated key message domain bs r.status) w Q ↔
    Q last (updated key message domain bs r.status) w (number r.status .I64) := by
  have ran := (completed (obs := obs) (w := w) (r := r) (HostPrefix.prepared h ok)).mpr ⟨admit,rfl,rfl⟩
  have typed := hostShape (HostPrefix.checked h ok budget) ran (shaped h ok budget)
  have bound : (result key message domain out r).buf.length < 2^64 := (width admit).symm ▸ ok.out
  exact returnStep h bound admit.1.1 typed

theorem wp (h : Signature p f g) (ok : Legal key message domain out) :
    WP Raw.source p f obs budget 2 first (frame key message domain out budget) w Q ↔
    ∀ r, Host.Admitted obs (requestAt key message domain out) (initial out) r →
      Q last (updated key message domain (result key message domain out r).buf r.status)
        w (number r.status .I64) := by
  rw [wpHost (x := body) (stack := []) (i := 0) (sp := span) (next := [ret])
    rfl rfl (HostPrefix.checked h ok budget) (shaped h ok budget)]
  have prep := HostPrefix.prepared h ok
  constructor
  · intro works r admit
    have ran := (completed (obs := obs) (w := w) (r := r) prep).mpr ⟨admit,rfl,rfl⟩
    exact (returns h ok admit).mp (works.2 _ _ ((exactStep prep).mp ⟨r,ran⟩))
  · intro valid
    refine ⟨by decide,?_⟩
    intro t u post
    obtain ⟨r,ran⟩ := (exactStep prep).mpr post
    obtain ⟨admit,rfl,rfl⟩ := (completed prep).mp ran
    exact (returns h ok admit).mpr (valid r admit)

def Ensures (key message domain out : Host.Bytes) (before : Effects.World) : Machine.Goal Raw.Block :=
  fun c m w v => c = last ∧ w = before ∧
    ∃ bytes z, m = updated key message domain bytes z ∧ v = number z .I64 ∧
      Contract (HostBuffers.integers out) (HostBuffers.integers bytes) z

theorem correct (h : Signature p f g) (ok : Legal key message domain out)
    (w : Effects.World) (rs : Tape obs) :
    let s := frame key message domain out budget
    ∃ ans, drive Raw.source (engine obs) p f budget 2 first ⟨s,w,rs⟩ = .success ans ∧
      Ensures key message domain out w ans.state ans.memory.calls ans.memory.world ans.value ∧
      Raw.Full.Correct Raw.source (engine obs) p f budget first ⟨s,w,rs⟩ ans := by
  have rule : WP Raw.source p f obs budget 2 first (frame key message domain out budget) w
      (Ensures key message domain out w) := by
    apply (HostPrefix.wp h ok).mpr
    intro r admit
    exact ⟨rfl,rfl,_,_,rfl,rfl,contract admit⟩
  exact wpCorrect rule (by rw [emptyBooks]; exact .nil) rs

end Makoto.S1.HostPrefix
