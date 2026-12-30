import HostProjectedRangeWrite

/-! Value arguments transfer bounds through the actual loan setup.
    Earlier mutable loans can leave holes. They cannot turn a different
    word into the supplied selector. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

variable {vs : List Full.Value} {views : Calls.Loans} {targets : Calls.Targets}
    {params : List Schema.Param} {elems : Nat → Bool} {dst : Option Nat}
    {ghosts : List Schema.Spec} {code : Block}

def sent (facts : Facts) (args : List Arg) : Facts := fun i n =>
  match args[i]? with
  | some (.Value o) => reads facts o n
  | _ => false

theorem preserve {param : Schema.Param} {arg : Arg} {v : Full.Value}
    (h : Valid s facts)
    (ok : Calls.pass p (elems k) s k param.mode arg = some (v,views,targets,t)) :
    Valid t facts := by
  have one : Calls.lend p elems s k [param] [arg] = some ([v],views,targets,t) := by
    simp [Calls.lend,ok]
  exact h.stays fun _ => Calls.lentStays one

theorem loan (h : Valid s facts) (known : args[i]? = some (.Value o))
    (bound : reads facts o n = true)
    (ok : Calls.lend p elems s k params args = some (vs,views,targets,t)) :
    ∃ v, vs[i]? = some v ∧ ∀ x, v = number x .Usize → 0 ≤ x ∧ x < (n : Int) := by
  induction params generalizing args k s i vs views targets with
  | nil => cases args <;> cases ok <;> contradiction
  | cons param params ih =>
    cases args with
    | nil => contradiction
    | cons arg args =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,_,_,_,pass,_,_,_,_,rest,rfl,rfl,rfl,rfl⟩ := ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at known
        subst arg
        cases mode : param.mode <;> rw [mode] at pass <;> try contradiction
        simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq,Prod.exists] at pass
        obtain ⟨_,_,read,rfl,_,_,_⟩ := pass
        exact ⟨_,rfl,fun x eq => limit h bound (eq ▸ read)⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at known ⊢
        exact ih (preserve (param := param) h pass) known rest

theorem transmit (h : Valid m.host.calls.live.store facts) (fn : p.fns[j]? = some g) (body : g.body = some code)
    (plain : g.intrinsic = none)
    (ok : perform oracle p m (.Call dst (.Fn j) args ghosts) = .ok d) :
    Valid d.data.host.calls.live.store (sent facts args) := by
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
  intro i n x fact hit
  unfold sent at fact
  split at fact <;> try contradiction
  rename_i arg read
  obtain ⟨v,slot,range⟩ := loan h read fact give
  refine range x (Option.some.inj (Eq.trans ?_ hit))
  exact ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp slot).choose).trans slot).symm

#print axioms preserve
#print axioms loan
#print axioms transmit
end Makoto.S1.HostReserve.Projected.Ranges
