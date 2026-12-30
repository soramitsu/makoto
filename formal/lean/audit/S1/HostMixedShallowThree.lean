import HostMixedShallowCounter

/-! Normalize the single runnable task after each allocation.
    A refusal exits and a grant leaves just the selected task,
    keeping all earlier cells and the newly issued cell. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.Shallow.Choice
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Offset.Alone
open Wrap (lowerNode)
open FirstWrap
variable {p : Schema.Program} {a v : Mutex.Start} {j : Constructor.Request}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs}
    {minimum slice level : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {mode : OptionStep.Mode} {g w : Schema.Func}

def single (v : Mutex.Start) (cells : Tasks.Table (Tasks.Cell Raw.Full.Value)) : Mutex.Table :=
  ⟨(freshTable v).tasks,cells⟩

theorem three {m : Mutex.Machine} {cell : Tasks.Cell Raw.Full.Value}
    {cells : Tasks.Table (Tasks.Cell Raw.Full.Value)} {i : Nat}
    {next : Nat → Mutex.Start} {u : Mutex.Start} {bit : Bool}
    (index : cells.next = i)
    (first : m.dispatch a = .newCell cell next)
    (second : m.dispatch (next i) = .next u)
    (third : m.dispatch u = if bit then .next v else .ret (number 2 .U8)) :
    Offset.Alone.Safe m (.running (single a cells)) ↔
      (bit = true → Offset.Alone.Safe m (.running (single v (cells.push cell)))) := by
  have only : Only (single a cells) a := alone a
  let t : Mutex.Table := ⟨((single a cells).resume 1 10 (next i)).tasks,cells.push cell⟩
  let s := t.resume 1 10 u
  have live : Only t (next i) := only.resume _
  have final : s.resume 1 10 v = single v (cells.push cell) := by
    have reached : Only (s.resume 1 10 v) v := (live.resume u).resume v
    exact congrArg (fun tasks => Tasks.Pool.mk tasks (cells.push cell))
      (Counter.sameTasks reached rfl)
  refine (Offset.Alone.reduce (m := m) only 3).trans ?_
  rw [Offset.Alone.run,first]
  subst i
  change Offset.Alone.Duties m (Offset.Alone.run m 2 t (next cells.next)) ↔ _
  rw [Offset.Alone.run,second]
  change Offset.Alone.Duties m (Offset.Alone.run m 1 s u) ↔ _
  rw [Offset.Alone.run,third]
  by_cases yes : bit = true
  · rw [if_pos yes,imp_iff_right yes,← final]
    rfl
  rw [if_neg yes]
  exact ⟨fun _ hit => False.elim (yes hit),fun _ => Offset.Alone.exitSafe⟩

#print axioms three
end Reader.Limit.Decision.Shallow.Choice
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
