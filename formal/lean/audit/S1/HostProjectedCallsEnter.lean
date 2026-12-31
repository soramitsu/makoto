import HostProjectedCallsStep

/-! Enter any checked direct callee, including a recursive edge.
    The suspended owner retains its post-call route and each target of
    an exclusive argument. Depth exhaustion happens at this call site. -/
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

theorem invoke (table : Family p ids) (h : Active p ids root a f L st fid saved m)
    (found : machine.fetch x = some (⟨.Call dst (.Fn i) args ghosts,site,loc⟩,y))
    (member : i ∈ ids) (fn : p.fns[i]? = some g) (plain : g.intrinsic = none)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (edge : Calls.callee StaticFlow.borrow p f st dst i args ghosts = some u)
    (rest : Route p ids f u (.block y::k)) (room : tick < a.budget.steps) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  obtain ⟨decl,code,body,checked⟩ := table i member g fn
  have effect : effectAt machine (engine obs a.oracle) p root m (.block x::k) =
      HostBox.ordinary m (Machine.perform p ⟨m.host.calls,m.host.world,m.host.tape⟩
        (.Call dst (.Fn i) args ghosts)) := by
    rw [effectAt,found]
    exact direct fn plain m a.oracle
  have height := h.height
  rcases StaticFlow.callStep fn body plain decl h.active
    (Calls.declaredParts h.decl).2.1 h.standing quiet edge m.host.world m.host.tape with
    ⟨fail,empty⟩|enteredOk
  · rw [fail] at effect
    exact .depth (by change saved.length+1 = a.budget.depth; omega) empty effect
  obtain ⟨child,up,start,enough,active,childId,dest,frameOk,back,slot,parent,_,tickets,
    suspended,lengths,sized,wait⟩ := enteredOk
  obtain ⟨upId,parentNames,childNames⟩ :=
    Borrow.beginCall h.names fn body plain h.standing quiet start
  rw [← dest] at wait
  let next := frame fid (.block y::k)
  have enteredOk : Active p ids root a g lengths (Static.begin g) i
      (next::saved) (entered m child up) := by
    refine ⟨decl,active,childId,frameOk,sized,childNames,?_,?_⟩
    · change m.host.calls.room - 1 + (saved.length+1) + 1 = a.budget.depth
      omega
    have held : Saved p ids root a.args f L up.back up.dst saved m.host.calls.saved := by
      rw [back,slot]
      exact h.held
    have current := Saved.caller h.decl parent (h.sized.fixed suspended)
      tickets parentNames wait rest held
    rw [upId,h.index] at current
    exact current
  apply moves (advice := {}) (mark := .call) (tick := tick+1) enteredOk (initial checked)
  · rw [start] at effect
    exact effect
  have low : ¬ saved.length + 1 ≥ a.budget.depth := by omega
  rw [Static.fetched' (k := k) rfl found room rfl,Calls.planCall rfl fn body]
  simp only [Raw.act,pc,low,if_false]
  rfl

#print axioms invoke
end Makoto.S1.HostReserve.Projected.CallsFlow
