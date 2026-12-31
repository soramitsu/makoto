import HostGrantedRelease
import HostParentReached

/-! Check all forty-eight slots of every new worker. Valid
    handles at positions one and two alone would still permit a
    forgotten alias in an unrelated slot. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor Entry Dispatch.Rules.Levels Coverage
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace IssuedPair
variable {p : Schema.Program} {b worker : Raw.Budget} {q v c : Start} {m : Mutex.Machine}
    {a : HostBox.Request emptyObs} {o : Heap.Oracle} {s : Cycle.Stamp} {act : Mutex.Act}
def Owns (c : Start) :=
  Projected.Grant.policy.view.stack c = [101,102]

def Supplies : Mutex.Act → Prop
  | .spawn _ c _ => Owns c
  | _ => True

theorem freshSocket (ok : Relay.Entry.Socket.offer p o q = some (v,c)) : Owns c := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,sent,rfl,rfl⟩ := ok
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,_,_,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  rfl

theorem freshLaunch (ok : Cycle.Launch p b q s v c) : Owns c := by
  obtain ⟨_,_,_,_,_,sent⟩ := ok.copies
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,_,_,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  rfl


theorem configuredChild (ok : Listener.Configured.Dispatches p b worker q v c) :
    Owns c := by
  obtain ⟨_,_,_,_,_,sent⟩ := ok.child
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  rfl

#print axioms freshSocket
#print axioms freshLaunch
#print axioms configuredChild
end IssuedPair
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
