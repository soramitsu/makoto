import HostHeapEarlyBranch

/-! Switch selection recovers the actual arm and its typed incoming
    frame. An arm with no fallthrough contributes no state to merge,
    but its binder and complete body are still checked. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
open Layer (Kept)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Results := List (Option Static.St)

def arms (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St)
    (moved : Bool) (ty : Schema.Ty) : List SwitchArm → Option Results
  | [] => some []
  | x::xs => do
    let start ← Static.arrive p f moved ty st x.pattern
    let result ← visit start x.body
    return result :: (← arms p visit f st moved ty xs)

def switched (p : Schema.Program) (visit : Scan) (f : Func) (st : Static.St)
    (op : Schema.Operand) (choices : List SwitchArm) : Option (Option Static.St) := do
  guard (Calls.gentle f (.Switch op choices) = true)
  let (ty,u) ← Static.operand p f st op
  guard (Static.exhaustive p ty (choices.map (·.pattern)) = true)
  let moved := match op with | .Move _ => true | _ => false
  let all ← arms p visit f u moved ty choices
  return merge all

variable {p : Schema.Program} {f : Func} {st : Static.St} {visit : Scan}
    {xs : List SwitchArm} {ty : Schema.Ty} {moved : Bool} {all : Results}

theorem armAt (checked : arms p visit f st moved ty xs = some all)
    (i : Nat) (x : SwitchArm) (found : xs[i]? = some x) :
    ∃ start z, Static.arrive p f moved ty st x.pattern = some start ∧
      visit start x.body = some z ∧ z ∈ all := by
  induction xs generalizing i all with
  | nil => simp at found
  | cons h xs ih =>
    simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at checked
    obtain ⟨start,tested,z,body,tail,rest,rfl⟩ := checked
    cases i with
    | zero =>
      simp at found
      subst h
      exact ⟨start,z,tested,body,by simp⟩
    | succ i =>
      obtain ⟨s,t,selected,run,member⟩ := ih rest i (by simpa using found)
      exact ⟨s,t,selected,run,by simp [member]⟩

variable {obs : Obs} {j : Job obs} {n site : Nat} {loc : Span}
    {op : Schema.Operand} {choices : List SwitchArm} {a : Option Static.St}

theorem selection (sub : Sound n j visit)
    (ok : switched j.p visit j.f st op choices = some a) :
    Runs n j st [⟨.Switch op choices,site,loc⟩] a := by
  intro s tick x k rest d le ready pos depth room
  cases d
  · exact Reach.zero
  rename_i d
  simp only [switched,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,quiet,ty,w,read,_,total,all,checked,rfl⟩ := ok
  have live := ready.frame
  obtain ⟨i,pat,start,t,ran,atPattern,arrive,model⟩ :=
    Static.selectOk live.model read total fun i pat atPattern => by
      simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
      obtain ⟨y,atArm,rfl⟩ := atPattern
      obtain ⟨v,_,known,_⟩ := armAt checked i y atArm
      exact ⟨v,known⟩
  simp only [List.getElem?_map,Option.map_eq_some_iff] at atPattern
  obtain ⟨y,atArm,rfl⟩ := atPattern
  obtain ⟨_,z,known,body,inside⟩ := armAt checked i y atArm
  rw [arrive] at known
  cases known
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store t := by
    intro l d decl slice
    refine Calls.insideStays (f := j.f) (d := {data := t,advice := {arm := i}})
      (k := .Switch op choices) ?_ ran
    intro boundSlot
    obtain ⟨arm,member,bound⟩ := List.mem_flatMap.mp boundSlot
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_,_,allowed,_⟩ := armAt checked j arm found
    rw [Calls.arrivedFlat allowed bound decl] at slice
    contradiction
  have free : ((Calls.touched (.Switch op choices)).all
      fun l => !s.host.calls.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  let mid := put s 0 s.stock t
  have frame := live.put (Calls.declaredParts ready.declared).2.1 model (live.tickets.selected ran)
  have typed : Ready j start mid := ready.write frame fixed 0 s.stock
  have exec : HostReserve.perform j.oracle j.p s (.Switch op choices) =
      .ok {data := mid,advice := {arm := i}} := by
    change HostBox.ordinary s (Machine.ordinary s.host
      (Calls.perform j.p s.host.calls (.Switch op choices))) = _
    simp only [Calls.perform,live.active,free,Calls.inside,Full.perform,ran]
    rfl
  obtain ⟨next,found,place⟩ := Series.head pos
  have enter : j.path 1 tick (.block x::k) s (tick+1)
      (.block (machine.start y.body)::.block next::k) mid :=
    Fork.push found exec frame.shape (by simp [Raw.plan,atArm]) rfl (by have := room.1;omega)
  have enough : Room j (tick+1) mid d := by
    obtain ⟨ticks,stock⟩ := room
    exact ⟨by omega,by change _ ≤ s.stock.length;omega⟩
  refine Reach.one enter rfl (Reach.bind
    (close (sub body) (by omega : d ≤ n) typed (by omega) enough (.block next::k)) ?_)
  rintro i z _ t _ paid ⟨rfl,held⟩
  exact Reach.here paid ⟨next,rfl,place,held.weaken inside⟩

#print axioms armAt
#print axioms selection
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Early
