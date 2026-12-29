import HostTaskClockBound

/-! Keep each constructor and publication step unchanged under two
    clocks allowing its call. Neither memory nor the oracle is varied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {b budget : Raw.Budget} {obs : Machine.Obs} {q : Node obs}

theorem sameMake (first : q.ctrl.ticks < b.steps) (second : q.ctrl.ticks < budget.steps)
    (depth : b.depth = budget.depth) (p : Schema.Program) (d : Request) (id : Nat) :
    make p budget q = make p b q ∧ registered p budget q d id = registered p b q d id := by
  constructor
  · simp only [make,caller,first,second,depth]
  simp only [registered,Constructor.next,sameEvent first second depth.symm]

theorem sameWrapper (first : q.ctrl.ticks < b.steps) (second : q.ctrl.ticks < budget.steps)
    (depth : b.depth = budget.depth) (p : Schema.Program) (x : Wrap) (o : Heap.Oracle) :
    wrapper p budget q = wrapper p b q ∧ result p budget q x o = result p b q x o := by
  constructor
  · simp only [wrapper,caller,first,second,depth]
  simp only [result,Constructor.next,sameEvent first second depth.symm]

#print axioms sameMake
#print axioms sameWrapper
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
