import HostProjectedFlowLoop

/-! A conditional pushes exactly the chosen arm. Empty blocks pop
    without charging a tick. Returning checks the actual typed value. -/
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

theorem pop (h : Context p f a st m) (empty : machine.rest x = [])
    (rest : Route p f st k) (tick : Nat) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  have hit : machine.fetch x = none := by
    have eq := machine.current x
    rw [empty,uncons] at eq
    exact Option.map_eq_none_iff.mp eq
  apply moves (advice := {}) (mark := .pop) (tick := tick) h rest
  · simp only [cursor,effectAt,hit]
  simp only [Raw.step,cursor,dispatch,hit,Raw.fetch,moving,Config.set]

theorem fork (h : Context p f a st m) (decl : Calls.declared p f = true)
    (found : machine.fetch x = some (⟨.If cond xs ys,site,loc⟩,y))
    (quiet : Calls.gentle f (.If cond xs ys) = true)
    (tested : Static.operand p f st cond = some (.Bool,u))
    (left : Route p f u (.block (machine.start xs)::.block y::k))
    (right : Route p f u (.block (machine.start ys)::.block y::k))
    (room : tick < a.budget.steps) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  obtain ⟨out,q,ran,fixed,frame,valid⟩ := Storage.test h.names h.frame
    (Calls.declaredParts decl).2.1 quiet tested a.oracle
  have live : Context p f a u (Across.put m 0 m.stock out) :=
    h.updated rfl fixed frame valid
  have route : Route p f u (.block (machine.start (if q then xs else ys))::.block y::k) := by
    cases q
    · exact right
    · exact left
  apply moves (advice := {condition := q}) (mark := .enter) (tick := tick+1) live route
  · simp only [cursor,effectAt,found]
    exact extendsSuccess ran
  rw [Static.fetched' (k := k) rfl found room rfl]
  rfl

theorem finish {arg : Option Schema.Operand}
    (h : Context p f a st m) (decl : Calls.declared p f = true)
    (found : machine.fetch x = some (⟨.Return arg,site,loc⟩,y))
    (leave : Across.exit p f st (.Return arg) = true)
    (room : tick < a.budget.steps) (k : Spine Window) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  simp only [Across.exit,Bool.and_eq_true,Option.isSome_iff_exists] at leave
  obtain ⟨quiet,_,act⟩ := leave
  obtain ⟨out,val,ret,shape,final,_⟩ := StaticFlow.declaredReturn (m := m.host.calls)
    (root := ⟨f,a.args⟩) rfl h.sized decl h.frame h.standing h.alone
      quiet act m.host.world m.host.tape
  refine .done (z := Across.put m 0 m.stock out) (v := val) ?_ shape ?_ final ?_
  · simp only [cursor,effectAt,found]
    change HostBox.ordinary _ (Machine.perform p
      ⟨m.host.calls,m.host.world,m.host.tape⟩ (.Return arg)) = _
    rw [ret]
    rfl
  · rw [Static.fetched' (k := k) rfl found room rfl]
    rfl
  have fn : p.fns[m.host.calls.live.fid]? = some f := h.standing.fn
  simp only [Calls.finish,Machine.put,fn,Bool.and_eq_true] at final
  exact Static.fitsHas final.2.1

#print axioms pop
#print axioms fork
#print axioms finish
end Makoto.S1.HostReserve.Projected.Flow
