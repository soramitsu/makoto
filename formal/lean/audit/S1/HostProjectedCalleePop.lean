import HostProjectedCalleePush

/-! A returned operand is read before the loans are collected.
    Record its value at the actual destination after restoring them. -/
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

variable {st : Stack} {arg : Option Schema.Operand}

def pop (st : Stack) (arg : Option Schema.Operand) : Stack :=
  match st.saved with
  | [] => clear
  | h::hs =>
    let source := (arg.bind Lengths.operand).bind st.active
    let rest := mask st.active (Calls.touched (.Return arg))
    ⟨resultAt (restore h.prior rest h.back) h.dst source,hs⟩

theorem read (valid : Post.Valid args s env)
    (ok : readOperand s o = some (v,t)) : Names args ((Lengths.operand o).bind env) v := by
  intro j fact
  obtain ⟨i,src,old⟩ := Option.bind_eq_some_iff.mp fact
  have hit := valid i j old
  rw [Lengths.sourceSlot src ok,Option.map_some] at hit
  exact Option.some.inj hit

theorem resumed (held : Valid args m.host.calls st)
    (done : perform oracle p m (.Return arg) = .ok d) :
    Valid args d.data.host.calls (pop st arg) := by
  obtain ⟨env,hs⟩ := st
  cases hs with
  | nil => exact erased _ _
  | cons h hs =>
    obtain ⟨live,history⟩ := held
    change History args (h::hs) _ _ _ at history
    cases older : m.host.calls.saved with
    | nil => rw [older] at history; contradiction
    | cons up tail =>
      rw [older] at history
      obtain ⟨out,ran,_,eq⟩ := source (m := m)
        (x := Calls.perform p m.host.calls (.Return arg)) done
      rw [eq]
      cases arg with
      | none =>
        simp only [Calls.perform,bindOk,mustOk,reqOk,Prod.exists,pureOk] at ran
        obtain ⟨_,_,_,_,_,_,⟨rfl,rfl⟩,ok⟩ := ran
        have rest : Post.Valid args m.host.calls.live.store (mask env []) := by
          exact masked live (fun _ _ => Calls.Same.refl)
        have emptyName : Names args none Full.unit := fun _ bad => nomatch bad
        exact answer older history rest emptyName ok
      | some o =>
        simp only [Calls.perform,bindOk,mustOk,reqOk,Prod.exists] at ran
        obtain ⟨_,_,_,_,_,_,got,ok⟩ := ran
        have remaining := masked live (fun i ne => Calls.operandSame (l := i) ne got)
        exact answer older history remaining (read live got) ok

#print axioms read
#print axioms resumed
end Makoto.S1.HostReserve.Projected.Callee
