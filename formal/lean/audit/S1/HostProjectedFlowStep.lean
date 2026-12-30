import HostProjectedFlowRoute

/-! Machine-level alternatives for one instruction with enough resources.
    The transition records the actual reply, including branch advice. -/
namespace Makoto.S1.HostReserve.Projected.Flow
open Schema Raw Full HostLive HostBox StaticBox
open StaticBox.Lap.Nested
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st u v w inv back : Static.St}
    {op : StmtKind} {site tick depth n : Nat} {loc : Schema.Span} {post : Option Static.St}
    {xs ys code : Block} {cond : Schema.Operand} {l : Raw.Loop}
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {k : Spine Window} {x y : Window} {c : Config Window} {first : Bool}

def Bad (c : Config Window) (m : HostBox.Memory obs) : Prop :=
  ∃ k x op site loc y, c.live.stack = .block x :: k ∧
    machine.fetch x = some (⟨op,site,loc⟩,y) ∧ BadIndex m op

inductive Step (p : Schema.Program) (f : Func) (a : Request obs)
    (c : Config Window) (m : HostBox.Memory obs) : Prop
  | go {d : HostBox.Change obs}
      (ok : Go machine (engine obs a.oracle) p f a.budget c m d)
      (later : Ready p f a (Raw.step machine p a.budget d.advice c).state d.data)
  | done {z : HostBox.Memory obs} {v : Full.Value}
      (hit : effectAt machine (engine obs a.oracle) p f m c.live.stack =
        .ok {data := z,result := some v})
      (shape : Calls.shape p z.host.calls = true)
      (exit : (Raw.step machine p a.budget {} c).status = .returned)
      (finish : Calls.finish p z.host.calls v = true) (typed : Static.Has p false f.ret v)
  | fault (bad : Bad c m)
      (hit : effectAt machine (engine obs a.oracle) p f m c.live.stack = .error .bounds)

theorem moves {advice : Raw.Advice} {mark : Raw.Mark}
    (after : Context p f a st z) (rest : Route p f st k)
    (effect : effectAt machine (engine obs a.oracle) p f m c.live.stack =
      .ok {data := z,advice := advice})
    (move : Raw.step machine p a.budget advice c = ⟨mark,.running,cursor a.fid tick k⟩) :
    Step p f a c m := by
  refine Step.go (d := {data := z,advice := advice})
    ⟨effect,after.frame.shape,congrArg Event.status move,rfl⟩ ?_
  exact ⟨st,k,tick,congrArg Event.state move,after,rest⟩

theorem atomic (h : Context p f a st m) (decl : Calls.declared p f = true)
    (found : machine.fetch x = some (⟨op,site,loc⟩,y))
    (checked : advance p f st op = some u) (rest : Route p f u (.block y::k))
    (room : tick < a.budget.steps) (stock : 0 < m.stock.length) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  rcases h.act decl stock checked site loc with ⟨bad,reject⟩ | ⟨z,ran,after,plan⟩
  · refine .fault ⟨_,_,_,_,_,_,rfl,found,bad⟩ ?_
    simp only [cursor,effectAt,found]
    exact reject
  apply moves (advice := {}) (mark := .next) (tick := tick+1) after rest
  · simp only [cursor,effectAt,found]
    exact ran
  rw [Static.fetched' (k := k) rfl found room rfl,plan]
  rfl

#print axioms moves
#print axioms atomic
end Makoto.S1.HostReserve.Projected.Flow
