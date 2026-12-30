import HostHeapLapBlock

/-! Follow the actual loop instruction, the charged top and the two
    uncharged control transitions. The guard may move an operand. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u : Static.St} {k m v : Spine Window}
    {s t r : Memory obs} {tick at' done n d : Nat} {l : Raw.Loop} {a : Plan}

theorem advance {a : Advice} {mark : Raw.Mark} (ok : Ready j st t)
    (effect : effectAt machine (HostReserve.engine obs j.oracle) j.p j.root s k =
      .ok {data := t,advice := a})
    (move : Raw.step machine j.p j.b a (j.cfg tick k) = ⟨mark,.running,j.cfg at' m⟩) :
    j.path 1 tick k s at' m t := by
  refine Live.more (d := {data := t,advice := a})
    ⟨effect,ok.frame.shape,congrArg Event.status move,rfl⟩ ?_
  rw [move]
  exact .here ..

def instruction (l : Raw.Loop) (flag : Bool) (loc : Span) : Stmt :=
  ⟨.While l.head l.cond l.invariants l.decreases l.body flag,l.site,loc⟩

theorem enter {x y : Window} {flag : Bool} {loc : Span}
    (found : machine.fetch x = some (instruction l flag loc,y))
    (ok : Ready j st s) (room : tick < j.b.steps) :
    j.path 1 tick (.block x::k) s (tick+1) (.loop l .top true::.block y::k) s := by
  apply advance (mark := .loop) (a := {}) ok
  · rw [effectAt,found]
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform j.p s.host.calls (instruction l flag loc).kind)) = _
    simp only [instruction,Calls.perform,ok.frame.active,must,bind,Except.bind]
    rfl
  rw [Static.fetched' (k := k) rfl found room rfl]
  rfl

theorem top {first : Bool} (ok : Ready j st s) (room : tick < j.b.steps) :
    j.path 1 tick (.loop l .top first::k) s (tick+1)
      (.block (machine.start l.head)::.loop l .head false::k) s := by
  apply advance (mark := .enter) (a := {}) ok rfl
  have left : ¬tick+1 > j.b.steps := Nat.not_lt.mpr room
  simp only [Raw.step,dispatch,Job.cfg,phaseStep,left,if_false]
  rfl

theorem back (ok : Ready j st s) :
    j.path 1 tick (.loop l .body false::k) s tick (.loop l .top false::k) s :=
  advance (mark := .next) (a := {}) ok rfl rfl

def next (l : Raw.Loop) (k : Spine Window) (q : Bool) : Spine Window :=
  if q then .block (machine.start l.body)::.loop l .body false::k else k

theorem choose (ok : Ready j st s) (check : Static.operand j.p j.f st l.cond = some (.Bool,u))
    (tick : Nat) (k : Spine Window) :
    ∃ (t : Memory obs) (q : Bool), t.next = s.next ∧ t.stock = s.stock ∧ Ready j u t ∧
      j.path 1 tick (.loop l .head false::k) s tick (next l k q) t := by
  obtain ⟨q,out,ran,model⟩ := Static.branchOk ok.frame.model check
  have post := ok.frame.put (Calls.declaredParts ok.declared).2.1 model (ok.frame.tickets.branch ran)
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store out :=
    fun _ _ _ _ => Calls.insideStays (f := j.f) (k := .If l.cond [] [])
      (d := {data := out,advice := {condition := q}}) (by simp [Calls.whole]) ran
  have frame := ok.write post fixed 0 s.stock
  refine ⟨put s 0 s.stock out,q,rfl,rfl,frame,?_⟩
  apply advance (mark := if q then .enter else .next) (a := {condition := q}) frame
  · change HostBox.ordinary s ((Machine.engine obs).branch
      ⟨s.host.calls,s.host.world,s.host.tape⟩ l.cond) = _
    simp only [Machine.engine,Calls.branch,Calls.condStill check,ran]
    rfl
  cases q <;> rfl

#print axioms advance
#print axioms enter
#print axioms top
#print axioms back
#print axioms choose
end Makoto.S1.HostReserve.StaticBox.Lap
