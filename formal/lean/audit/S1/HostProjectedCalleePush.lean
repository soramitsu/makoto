import HostProjectedCalleeStack

/-! Push an actual typed call frame. The argument transfer fixes
    both the child inputs and the caller locations to be restored. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {st : Stack} {dst : Option Nat} {inputs : List Arg}
    {ghosts : List Spec} {code : Block}

def push (st : Stack) (dst : Option Nat) (inputs : List Arg) : Stack :=
  ⟨supplied st.active inputs,
    ⟨mask st.active (inputs.flatMap Calls.claimed),loans 0 inputs,dst⟩::st.saved⟩

theorem entered (held : Valid args m.host.calls st)
    (idx : p.fns[j]? = some g) (body : g.body = some code) (plain : g.intrinsic = none)
    (done : perform oracle p m (.Call dst (.Fn j) inputs ghosts) = .ok d) :
    Valid args d.data.host.calls (push st dst inputs) := by
  rw [CallsFlow.direct idx plain] at done
  have unmarked : Machine.marked p (.Call dst (.Fn j) inputs ghosts) = false := by
    simp [Machine.marked,idx,plain]
  simp only [Machine.perform,unmarked,Bool.false_eq_true,if_false] at done
  obtain ⟨_,ran,_,eq⟩ := source (m := m)
    (x := Calls.perform p m.host.calls (.Call dst (.Fn j) inputs ghosts)) done
  have reach : Calls.reach p m.host.calls dst j inputs ghosts =
      Calls.call p m.host.calls dst j inputs ghosts := by
    simp only [Calls.reach,idx,must,Bind.bind,Except.bind,Calls.opOf,body,Calls.output,Calls.readTarget,
      Option.isSome_some,Bool.true_or,if_true,Bool.false_eq_true,if_false]
  simp only [Calls.perform,reach,Calls.call,bindOk,reqOk,mustOk,pureOk,Prod.exists] at ran
  obtain ⟨_,_,_,_,callee,_,_,_,vs,_,_,_,give,_,_,_,_,rfl⟩ := ran
  rw [eq]
  have kept := masked held.1 (Calls.lent give).1
  obtain ⟨back,child⟩ := lent (pad := List.replicate (callee.locals.length-vs.length) Full.empty)
    held.1 give
  exact ⟨child,back,rfl,kept,held.2⟩

#print axioms entered
end Makoto.S1.HostReserve.Projected.Callee
