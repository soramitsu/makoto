import HostTypedReserveExecute
import HostTypedHostLocal
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {a : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

theorem reserveBoth (clear : NoTimers p) (ok : HostReserve.enter p a = .success out)
    (codes : Codes Raw.Full.Value) (seed : Seed) : ReserveScheduled p a codes seed out :=
  mixedBoth (fun cur f => reserve cur obs a.oracle f clear) ok codes seed

def MixedReplay (p : Schema.Program) (a : HostBox.Request obs)
    (out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value) :=
  NoTimers p → ReserveWorker p a out ∧
    ∀ codes seed, ReserveScheduled p a codes seed out ∧
      runReserve p a codes seed = some (reserveTrace seed out)

theorem completed (ok : HostReserve.enter p a = .success out) : MixedReplay p a out := by
  intro clear
  have plainAll := fun f => reserve Raw.machine obs a.oracle f clear
  refine ⟨reserveWorker plainAll ok,?_⟩
  intro codes seed
  exact ⟨reserveBoth clear ok codes seed,(runReserveIff plainAll).mpr ⟨out,ok,rfl⟩⟩

theorem reserveEntry {bytes : List UInt8} (read : Raw.decodeAll bytes = some p)
    (clear : NoTimers p) (codes : Codes Raw.Full.Value) (seed : Seed)
    (log : Playback Raw.Window (HostBox.Memory obs) Raw.Full.Value) :
    runReserve p a codes seed = some log ↔
      ∃ out, HostReserve.entry bytes a = .success out ∧ log = reserveTrace seed out := by
  simp only [HostReserve.entry,read]
  exact runReserveIff (fun f => reserve Raw.machine obs a.oracle f clear)

#print axioms reserveBoth
#print axioms completed
#print axioms reserveEntry
end Makoto.S1.Cooperative.Network.Typed
