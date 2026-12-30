import HostProjectedRankFlags

/-! Reconstruct a false argument from the actual lending operation,
    including calls with other exclusive and shared arguments. -/
namespace Makoto.S1.HostReserve.Projected.Controls
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}

variable {vs : List Full.Value} {views : Calls.Loans} {targets : Calls.Targets}
    {params : List Schema.Param} {elems : Nat → Bool} {dst : Option Nat}
    {ghosts : List Schema.Spec} {code : Block}

theorem constantAt (ok : constantSlot args = some i) :
    args[i]? = some (.Value (.Const (.Bool false))) := by
  fun_induction constantSlot args generalizing i
  case case1 => contradiction
  case case2 => cases ok; rfl
  case case3 ih =>
    obtain ⟨_,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ih eq

theorem lent (known : args[i]? = some (.Value (.Const (.Bool false))))
    (ok : Calls.lend p elems s k params args = some (vs,views,targets,t)) :
    vs[i]? = some (bit false) := by
  induction params generalizing args k s i vs views targets with
  | nil => cases args <;> cases ok <;> contradiction
  | cons param params ih =>
    cases args with
    | nil => contradiction
    | cons a args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨_,_,_,_,pass,_,_,_,_,rest,rfl,rfl,rfl,rfl⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at known
        subst a
        cases mode : param.mode <;> rw [mode] at pass <;> try contradiction
        cases pass
        rfl
      | succ i =>
        rw [List.getElem?_cons_succ] at known ⊢
        exact ih known rest

theorem forwarded (fn : p.fns[j]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none)
    (ok : perform oracle p m (.Call dst (.Fn j) args ghosts) = .ok d) :
    Holds d.data.host.calls.live.store (constantSlot args) := by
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
  intro i slot
  have got := lent (constantAt slot) give
  rw [eq]
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).choose).trans got

#print axioms constantAt
#print axioms lent
#print axioms forwarded
end Makoto.S1.HostReserve.Projected.Controls
