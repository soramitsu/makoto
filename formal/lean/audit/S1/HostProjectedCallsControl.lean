import HostProjectedCallsAtomic

/-! Preserve every suspended caller across control-only transitions
    and both outcomes of tests in the current function. -/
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

variable {flag : Bool}

theorem enterLoop (h : Active p ids root a f L st fid saved m)
    (found : machine.fetch x = some (Lap.instruction l flag loc,y))
    (sub : Static.Sub p f st inv) (cycle : Cycle p ids f l inv u v back)
    (rest : Route p ids f v (.block y::k)) (room : tick < a.budget.steps) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  apply moves (advice := {}) (mark := .loop) (tick := tick+1) (h.weaken sub)
    (.top (first := true) cycle rest)
  · simp only [pc,frame,effectAt,found]
    change HostBox.ordinary m (Machine.ordinary m.host
      (Calls.perform p m.host.calls (Lap.instruction l flag loc).kind)) = _
    simp only [Lap.instruction,Calls.perform,h.active.active,must,bind,Except.bind]
    rfl
  rw [Static.fetched' (k := k) rfl found room rfl]
  rfl

theorem top (h : Active p ids root a f L inv fid saved m) (cycle : Cycle p ids f l inv u v back)
    (rest : Route p ids f v k) (room : tick < a.budget.steps) (first : Bool) :
    Step p ids root a (pc fid saved tick (.loop l .top first::k)) m := by
  apply moves (advice := {}) (mark := .enter) (tick := tick+1) h
    (beginBlock cycle.head (.head cycle rest)) rfl
  have left : ¬tick+1 > a.budget.steps := Nat.not_lt.mpr room
  simp only [Raw.step,dispatch,pc,frame,phaseStep,left,if_false]
  rfl

theorem repeatAt (h : Active p ids root a f L back fid saved m) (cycle : Cycle p ids f l inv u v back)
    (rest : Route p ids f v k) (tick : Nat) :
    Step p ids root a (pc fid saved tick (.loop l .body false::k)) m :=
  moves (advice := {}) (mark := .next) (tick := tick) (h.weaken cycle.stable)
    (.top (first := false) cycle rest) rfl rfl

theorem choose (h : Active p ids root a f L u fid saved m)
    (cycle : Cycle p ids f l inv u v back) (rest : Route p ids f v k) (tick : Nat) :
    Step p ids root a (pc fid saved tick (.loop l .head false::k)) m := by
  obtain ⟨q,out,ran,model⟩ := Static.branchOk h.active.model cycle.test
  have post := h.active.put (Calls.declaredParts h.decl).2.1 model (h.active.tickets.branch ran)
  have fixed : Calls.Fixed p f m.host.calls.live.store out :=
    fun _ _ _ _ => Calls.insideStays (f := f) (k := .If l.cond [] [])
      (d := {data := out,advice := {condition := q}}) (by simp [Calls.whole]) ran
  have live : Active p ids root a f L v fid saved (Across.put m 0 m.stock out) :=
    h.updated rfl fixed post (Storage.branched h.names ran)
  have route : Route p ids f v (Lap.next l k q) := by
    cases q
    · exact rest
    · exact beginBlock cycle.body (.body cycle rest)
  apply moves (advice := {condition := q}) (mark := if q then .enter else .next)
    (tick := tick) live route
  · change HostBox.ordinary m ((Machine.engine obs).branch
      ⟨m.host.calls,m.host.world,m.host.tape⟩ l.cond) = _
    simp only [Machine.engine,Calls.branch,Calls.condStill cycle.test,ran]
    rfl
  cases q <;> rfl

theorem pop (h : Active p ids root a f L st fid saved m) (empty : machine.rest x = [])
    (rest : Route p ids f st k) (tick : Nat) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  have hit : machine.fetch x = none := by
    have eq := machine.current x
    rw [empty,uncons] at eq
    exact Option.map_eq_none_iff.mp eq
  apply moves (advice := {}) (mark := .pop) (tick := tick) h rest
  · simp only [pc,frame,effectAt,hit]
  simp only [Raw.step,pc,frame,dispatch,hit,Raw.fetch,moving,Config.set]

theorem fork (h : Active p ids root a f L st fid saved m)
    (found : machine.fetch x = some (⟨.If cond xs ys,site,loc⟩,y))
    (quiet : Calls.gentle f (.If cond xs ys) = true)
    (tested : Static.operand p f st cond = some (.Bool,u))
    (left : Route p ids f u (.block (machine.start xs)::.block y::k))
    (right : Route p ids f u (.block (machine.start ys)::.block y::k))
    (room : tick < a.budget.steps) :
    Step p ids root a (pc fid saved tick (.block x::k)) m := by
  obtain ⟨out,q,ran,fixed,post,valid⟩ := Storage.test h.names h.active
    (Calls.declaredParts h.decl).2.1 quiet tested a.oracle
  have live : Active p ids root a f L u fid saved (Across.put m 0 m.stock out) :=
    h.updated rfl fixed post valid
  have route : Route p ids f u (.block (machine.start (if q then xs else ys))::.block y::k) := by
    cases q
    · exact right
    · exact left
  apply moves (advice := {condition := q}) (mark := .enter) (tick := tick+1) live route
  · simp only [pc,frame,effectAt,found]
    exact extendsSuccess ran
  rw [Static.fetched' (k := k) rfl found room rfl]
  rfl

#print axioms enterLoop
#print axioms top
#print axioms repeatAt
#print axioms choose
#print axioms pop
#print axioms fork
end Makoto.S1.HostReserve.Projected.CallsFlow
