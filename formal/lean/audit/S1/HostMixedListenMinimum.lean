import HostMixedListenCost

/-! The two configuration readers each pay at least eight ticks.
    Main also pays two calls, two copies, four listening steps
    and the call to empty_stats, which itself pays three ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Minimum
open Mutex.Accept.Nested.After.Minimum (cert check decrease monotone)
variable {p : Schema.Program} {obs : Machine.Obs} {f : Schema.Func}
    {b : Raw.Budget} {c : Raw.Config Raw.Window} {n k need : Nat}

variable {req : HostBox.Request obs} {r : Sample obs} {x : Second obs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial obs}

def enough (p : Schema.Program) (i cost : Nat) :=
  p.fns[i]?.any fun f => f.body.any fun code =>
    cert p 12 cost (Raw.start Raw.machine i code).stack

def checked (p : Schema.Program) :=
  enough p 8 8 && enough p 9 8 && enough p 15 3

theorem each (h : Context p req r x q addr cap) (ok : checked p = true)
    (made : Filled p r x y) :
    8 ≤ r.answer.state.ticks ∧ 8 ≤ x.answer.state.ticks ∧ 3 ≤ y.out.state.ticks := by
  simp only [checked,enough,h.first.shape.callee,h.first.child,h.second.fn,h.second.body,
    made.fn,made.body,Option.any_some,Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,c⟩ := ok
  exact ⟨lower a h.first.run,lower b h.second.run,lower c made.ran⟩

theorem bound (h : Context p req r x q addr cap) (ok : checked p = true)
    (made : Filled p r x y) : 28 ≤ (position r x q y).ticks := by
  obtain ⟨first,second,stats⟩ := each h ok made
  change 28 ≤ 1+r.answer.state.ticks+1+1+x.answer.state.ticks+1+4+1+y.out.state.ticks
  omega

#print axioms each
#print axioms bound
end Reader.Limit.Decision.Minimum
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
