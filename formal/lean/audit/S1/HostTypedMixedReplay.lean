import HostTypedReserve
import HostTypedHost
import HostTypedMixedTable
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {obs : HostLive.Machine.Obs} {p : Schema.Program} {a : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

open Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

variable {bs : List UInt8} {f : Func}

theorem realizes : Mixed.Realizes (@MixedReplay) := fun ok => completed ok

/-- The exact postcondition applies to the result obtained by the
    scheduler, including its final store after allocation and host I/O. -/
def Returned [Meaning] (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) :=
  ∃ out, HostReserve.entry bs a = .success out ∧
    Promises p f a.args out.memory.host.calls.live.store out.value ∧
    ReserveWorker p a out ∧ ∀ codes seed, ReserveScheduled p a codes seed out ∧
      runReserve p a codes seed = some (reserveTrace seed out)

theorem finishedHost [Meaning] (pass : noTimers p = true)
    (ok : Mixed.Completed (@MixedReplay) bs p a f) : Returned bs p a f := by
  obtain ⟨res,_,_,entry,run,_,post⟩ := ok
  exact ⟨res,entry,post,run (scanned pass)⟩

def Limited (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) :=
  Mixed.Refused bs p a ∧ ∀ codes seed, runReserve p a codes seed = none

theorem limitedHost (pass : noTimers p = true) (no : Mixed.Refused bs p a) :
    Limited bs p a := by
  refine ⟨no,?_⟩
  obtain ⟨site,ticks,_,run,_⟩ := no
  intro codes seed
  cases played : runReserve p a codes seed with
  | none => rfl
  | some answer =>
    obtain ⟨o,yes,_⟩ := (runReserveIff fun _ => reserveScan.mpr pass).mp played
    rw [run] at yes
    contradiction

def Ordinary [Meaning] (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) :=
  Returned bs p a f ∨ Limited bs p a

theorem ordinaryUnique [Meaning] (success : Returned bs p a f) (stop : Limited bs p a) :
    False := by
  obtain ⟨_,yes,_⟩ := success
  obtain ⟨⟨_,_,_,_,bad⟩,_⟩ := stop
  rw [bad] at yes
  contradiction

#print axioms realizes
#print axioms finishedHost
#print axioms limitedHost
#print axioms ordinaryUnique
end Makoto.S1.Cooperative.Network.Typed
