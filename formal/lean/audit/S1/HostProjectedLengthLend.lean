import HostProjectedLengthBorrow

/-! Pull both ends of a length relation back through lending,
    including preceding exclusive loans, argument reordering and
    unused frame slots. No result of the callee is assumed. -/
namespace Makoto.S1.HostReserve.Projected.Lengths
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {rel : Links} {x : Int}

variable {vs : List Full.Value} {views : Calls.Loans} {targets : Calls.Targets}
    {params : List Schema.Param} {elems : Nat → Bool} {dst : Option Nat}
    {ghosts : List Schema.Spec} {code : Block}

variable {key : Observation}

def refers : Arg → Option Nat
  | .Value o => operand o
  | .Shared ⟨l,[]⟩ | .Mut ⟨l,[]⟩ => some l
  | _ => none

def supplied (args : List Arg) : Origin := fun i => args[i]?.bind refers

theorem passed {v : Full.Value} {arg : Arg} {mode : ParamMode}
    (origin : refers arg = some j) (seen : shows v key)
    (ok : Calls.pass p (elems k) s k mode arg = some (v,views,targets,t)) :
    At s.locals j key := by
  unfold refers at origin
  split at origin <;> try contradiction
  all_goals cases mode <;> try contradiction
  all_goals
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  · obtain ⟨_,_,read,rfl,_⟩ := ok
    exact ⟨_,sourceSlot origin read,seen⟩
  · cases origin
    obtain ⟨_,read,rfl,_⟩ := ok
    exact shared read seen
  · cases origin
    obtain ⟨_,_,read,rfl,_⟩ := ok
    exact exclusive read seen

theorem priorArg {pad : List Full.Value}
    (ok : Calls.lend p elems s k params args = some (vs,views,targets,t))
    (origin : supplied args i = some j) (seen : At (vs ++ pad) i key) :
    At s.locals j key := by
  induction params generalizing args k s i vs views targets with
  | nil =>
    cases args <;> contradiction
  | cons param params ih =>
    cases args with
    | nil => contradiction
    | cons arg args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,looks,back,u,pass,_,_,_,_,rest,rfl,rfl,rfl,rfl⟩ := ok
      cases i with
      | zero =>
        obtain ⟨_,eq,val⟩ := seen
        cases eq
        exact passed origin val pass
      | succ i =>
        have one : Calls.lend p elems s k [param] [arg] = some ([v],looks,back,u) := by
          simp [Calls.lend,pass]
        exact unchanged (Calls.lentStays one) (ih rest origin seen)

theorem callee (fn : p.fns[j]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none)
    (ok : perform oracle p m (.Call dst (.Fn j) args ghosts) = .ok d) :
    Back m.host.calls.live.store d.data.host.calls.live.store (supplied args) := by
  rw [CallsFlow.direct fn plain] at ok
  have unmarked : Machine.marked p (.Call dst (.Fn j) args ghosts) = false := by
    simp [Machine.marked,fn,plain]
  simp only [Machine.perform,unmarked,Bool.false_eq_true,if_false] at ok
  obtain ⟨_,ran,_,eq⟩ := source (m := m)
    (x := Calls.perform p m.host.calls (.Call dst (.Fn j) args ghosts)) ok
  have reach : Calls.reach p m.host.calls dst j args ghosts =
      Calls.call p m.host.calls dst j args ghosts := by
    simp only [Calls.reach,fn,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
      Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false]
  simp only [Calls.perform,reach,Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
  obtain ⟨_,_,_,_,_,_,_,_,vs,_,_,_,give,_,_,_,_,rfl⟩ := ran
  rw [eq]
  intro i j key old now
  exact priorArg give old now

#print axioms passed
#print axioms priorArg
#print axioms callee
end Makoto.S1.HostReserve.Projected.Lengths
