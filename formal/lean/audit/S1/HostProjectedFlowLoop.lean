import HostProjectedFlowStep

/-! Enter and repeat loops over the raw cursor. Only loop tops consume
    time. The branch and back-edge control moves still cost fuel. -/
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

variable {flag : Bool}

theorem enter (h : Context p f a st m)
    (found : machine.fetch x = some (Lap.instruction l flag loc,y))
    (sub : Static.Sub p f st inv) (cycle : Cycle p f l inv u v back)
    (rest : Route p f v (.block y::k)) (room : tick < a.budget.steps) :
    Step p f a (cursor a.fid tick (.block x::k)) m := by
  apply moves (advice := {}) (mark := .loop) (tick := tick+1) (weaker h sub)
    (.top (first := true) cycle rest)
  · simp only [cursor,effectAt,found]
    change HostBox.ordinary m (Machine.ordinary m.host
      (Calls.perform p m.host.calls (Lap.instruction l flag loc).kind)) = _
    simp only [Lap.instruction,Calls.perform,h.frame.active,must,bind,Except.bind]
    rfl
  rw [Static.fetched' (k := k) rfl found room rfl]
  rfl

theorem top (h : Context p f a inv m) (cycle : Cycle p f l inv u v back)
    (rest : Route p f v k) (room : tick < a.budget.steps) (first : Bool) :
    Step p f a (cursor a.fid tick (.loop l .top first::k)) m := by
  apply moves (advice := {}) (mark := .enter) (tick := tick+1) h
    (beginBlock cycle.head (.head cycle rest)) rfl
  have left : ¬tick+1 > a.budget.steps := Nat.not_lt.mpr room
  simp only [Raw.step,dispatch,cursor,phaseStep,left,if_false]
  rfl

theorem repeatAt (h : Context p f a back m) (cycle : Cycle p f l inv u v back)
    (rest : Route p f v k) (tick : Nat) :
    Step p f a (cursor a.fid tick (.loop l .body false::k)) m :=
  moves (advice := {}) (mark := .next) (tick := tick) (weaker h cycle.stable)
    (.top (first := false) cycle rest) rfl rfl

theorem choose (h : Context p f a u m) (decl : Calls.declared p f = true)
    (cycle : Cycle p f l inv u v back) (rest : Route p f v k) (tick : Nat) :
    Step p f a (cursor a.fid tick (.loop l .head false::k)) m := by
  obtain ⟨q,out,ran,model⟩ := Static.branchOk h.frame.model cycle.test
  have post := h.frame.put (Calls.declaredParts decl).2.1 model (h.frame.tickets.branch ran)
  have fixed : Calls.Fixed p f m.host.calls.live.store out :=
    fun _ _ _ _ => Calls.insideStays (f := f) (k := .If l.cond [] [])
      (d := {data := out,advice := {condition := q}}) (by simp [Calls.whole]) ran
  have live : Context p f a v (Across.put m 0 m.stock out) :=
    h.updated rfl fixed post (Storage.branched h.names ran)
  have route : Route p f v (Lap.next l k q) := by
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

#print axioms enter
#print axioms top
#print axioms repeatAt
#print axioms choose
end Makoto.S1.HostReserve.Projected.Flow
