import HostTaskClockBound
import HostCellEntryRecap

/-! Vary the caller's allowance, keeping the input, oracle, heap
    and tape fixed. A handoff uses the original scheduler node. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

abbrev atClock (n : Nat) := recap packet n

theorem Cut.opened (h : Cut bs p q d) :
    ∃ f c t, Opening p packet q f c t := by
  have hand := h.start
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded] at hand
  exact Dispatch.handoff.mp hand

theorem Cut.before (h : Cut bs p q d) (low : n ≤ 28) :
    ∃ j ticks, Dispatch.read bs (atClock n) = .ordinary (.rejected .limit j ticks) := by
  obtain ⟨_,_,_,opening⟩ := h.opened
  obtain ⟨miss,j,ticks,lim⟩ := lateClock (m := n) opening (by rw [h.atSite.1];exact low)
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded]
  exact ⟨j,ticks,Dispatch.ordinary.mpr ⟨miss,lim⟩⟩

theorem Cut.later (h : Cut bs p q d) (room : 28 < n) :
    Dispatch.read bs (atClock n) = .handoff q := by
  obtain ⟨f,c,t,opening⟩ := h.opened
  simp only [Dispatch.read,EchoLock.decodeExact,h.decoded]
  exact Dispatch.handoff.mpr ⟨f,c,t,recapped (m := n) opening (by rw [h.atSite.1];exact room)⟩


#print axioms Cut.opened
#print axioms Cut.before
#print axioms Cut.later
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
