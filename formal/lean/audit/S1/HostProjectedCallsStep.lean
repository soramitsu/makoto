import HostProjectedCallsStack

/-! A checked direct call may also run out of frame capacity. This
    refusal occurs at the exact depth bound, before the transfer. -/
namespace Makoto.S1.HostReserve.Projected.CallsFlow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {g root : Func} {ids : List Nat} {i j : Nat} {dst : Option Nat} {args : List Arg}
    {ghosts : List Spec} {x y : Window} {k : Spine Window}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {saved : List (Raw.Frame Window)} {L : Nat → Nat} {fid : Nat} {c : Config Window}

inductive Step (p : Schema.Program) (ids : List Nat) (root : Func) (a : Request obs)
    (c : Config Window) (m : HostBox.Memory obs) : Prop
  | go {d : HostBox.Change obs}
      (ok : Go machine (engine obs a.oracle) p root a.budget c m d)
      (later : Ready p ids root a (Raw.step machine p a.budget d.advice c).state d.data)
  | done {z : HostBox.Memory obs} {v : Full.Value}
      (hit : effectAt machine (engine obs a.oracle) p root m c.live.stack =
        .ok {data := z,result := some v})
      (shape : Calls.shape p z.host.calls = true)
      (exit : (Raw.step machine p a.budget {} c).status = .returned)
      (finish : Calls.finish p z.host.calls v = true) (typed : Static.Has p false root.ret v)
  | fault (bad : Flow.Bad c m)
      (hit : effectAt machine (engine obs a.oracle) p root m c.live.stack = .error .bounds)
  | depth (height : c.saved.length + 1 = a.budget.depth)
      (empty : m.host.calls.room = 0)
      (hit : effectAt machine (engine obs a.oracle) p root m c.live.stack = .error .limit)

theorem moves {advice : Raw.Advice} {mark : Raw.Mark}
    (after : Active p ids root a f L st fid saved z) (rest : Route p ids f st k)
    (effect : effectAt machine (engine obs a.oracle) p root m c.live.stack =
      .ok {data := z,advice := advice})
    (move : Raw.step machine p a.budget advice c = ⟨mark,.running,pc fid saved tick k⟩) :
    Step p ids root a c m := by
  refine Step.go (d := {data := z,advice := advice})
    ⟨effect,after.active.shape,congrArg Event.status move,rfl⟩ ?_
  exact ⟨_,_,_,_,_,_,_,congrArg Event.state move,after,rest⟩

theorem direct (fn : p.fns[i]? = some g) (plain : g.intrinsic = none)
    (m : HostBox.Memory obs) (o : Heap.Oracle) :
    perform o p m (.Call dst (.Fn i) args ghosts) =
      HostBox.ordinary m (Machine.perform p ⟨m.host.calls,m.host.world,m.host.tape⟩
        (.Call dst (.Fn i) args ghosts)) := by
  simp [perform,HostReserve.perform,HostReserve.marked,HostBox.perform,HostBox.marked,fn,plain]

#print axioms moves
#print axioms direct
end Makoto.S1.HostReserve.Projected.CallsFlow
