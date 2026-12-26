import HostPrefix

/-! The published sign_prefix contract follows from the completed call
    for every admitted observation and every valid buffer length. -/
namespace Makoto.S1.HostPrefix
open Schema Raw.Full HostLive HostBuffers
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {key message domain out : Host.Bytes} {obs : Machine.Obs} {r : Host.Reply}

def requestAt (key message domain out : Host.Bytes) :=
  (site key message domain out).call

def initial (out : Host.Bytes) : Host.State := ⟨0,out⟩
def result (key message domain out : Host.Bytes) (r : Host.Reply) :=
  Host.applyReply (requestAt key message domain out) (initial out) r

structure Contract (old current : List Int) (z : Int) : Prop where
  same : Seq.len current = Seq.len old
  status : (-4095 ≤ z ∧ z < 0) ∨ z = 96
  small : Seq.len current < 96 → z < 0
  first : 0 < Seq.len current ∧ Seq.len current < 96 → Seq.get current 0 = Seq.get old 0
  suffix : Seq.len current > 96 → Seq.get current 96 = Seq.get old 96

theorem contract (admit : Host.Admitted obs (requestAt key message domain out) (initial out) r) :
    Contract (integers out) (integers (result key message domain out r).buf) r.status := by
  let old := integers out
  let current := integers (result key message domain out r).buf
  have facts := hostFacts admit
  have range : (-4095 ≤ r.status ∧ r.status ≤ -1) ∨ r.status = 96 := facts.range
  have same : Seq.len current = Seq.len old := facts.sameLength
  have fail (short : Seq.len current < 96) : current = old ∧ r.status < 0 := by
    apply facts.invalid
    change ¬((0 : Int) ≤ 0 ∧ (0 : Int) ≤ 96 ∧ (96 : Int) ≤ Seq.len old)
    omega
  refine ⟨same,?_,fun short => (fail short).2,?_,?_⟩
  · omega
  · intro short
    exact congrArg (fun xs => Seq.get xs 0) (fail short.2).1
  · intro _
    exact facts.frame 96 (.inr (Int.le_refl 96))

theorem width (admit : Host.Admitted obs (requestAt key message domain out) (initial out) r) :
    (result key message domain out r).buf.length = out.length :=
  (Host.frame admit).1

end Makoto.S1.HostPrefix
