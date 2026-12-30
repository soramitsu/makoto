import HostProjectedEdgeClaims

/-! Recover the argument list of the actual direct invocation, even
    before the callee has run a single instruction. The shape check on
    its fresh frame applies to the exact values that were lent. -/
namespace Makoto.S1.HostReserve.Projected.Edge
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {site used : Nat} {loc : Schema.Span} {x y : Window} {inputs : List Arg}
    {ghosts : List Spec} {dst : Option Nat} {vs : List Full.Value} {st : Callee.Stack}
    {bytes : List UInt8} {code : Block} {paths : List Post.Path} {tgt : Config Window}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

def Typed (p : Schema.Program) (g : Func) (vs : List Full.Value) :=
  ∀ (i : Nat) v (decl : LocalDecl), vs[i]? = some v → g.locals[i]? = some decl →
    Full.fits p true 64 decl.ty v = true

theorem loan (idx : p.fns[j]? = some g) (body : g.body = some code) (plain : g.intrinsic = none)
    (done : perform oracle p m (.Call dst (.Fn j) inputs ghosts) = .ok d)
    (shape : Calls.shape p d.data.host.calls = true) :
    ∃ vs looks back t, Calls.lend p (Calls.elems p g) m.host.calls.live.store 0
      g.params inputs = some (vs,looks,back,t) ∧ Typed p g vs := by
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
  obtain ⟨_,_,_,_,_,fn,_,_,vs,looks,back,t,give,_,_,_,_,rfl⟩ := ran
  cases fn.symm.trans idx
  refine ⟨vs,looks,back,t,give,?_⟩
  rw [eq] at shape
  simp only [Calls.shape,Calls.State.acts,List.all_cons,idx,Full.typed,Bool.and_eq_true,
    Static.zipAll] at shape
  intro i v decl read sourceDecl
  apply shape.1.2 i v decl _ sourceDecl
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,read]

theorem reached (table : CallsFlow.Family p ids) (ready : CallsFlow.Ready p ids root a c m)
    (paid : spent machine a.budget c = false) (space : c.saved.length + 1 < a.budget.depth)
    (stock : 0 < m.stock.length)
    (top : c.live.stack = .block x :: stack)
    (found : machine.fetch x = some (⟨.Call dst (.Fn j) inputs ghosts,site,loc⟩,y))
    (idx : p.fns[j]? = some g) (body : g.body = some code) (plain : g.intrinsic = none) :
    ∃ vs looks back t, Calls.lend p (Calls.elems p g) m.host.calls.live.store 0
      g.params inputs = some (vs,looks,back,t) ∧ Typed p g vs := by
  cases CallsFlow.progress table ready paid stock with
  | depth _ _ _ => omega
  | fault bad _ =>
    obtain ⟨_,_,_,_,_,_,eq,read,_,_,_,rfl,_⟩ := bad
    cases eq.symm.trans top
    cases read.symm.trans found
  | go ok _ =>
    have hit := ok.1
    rw [top,effectAt,found] at hit
    exact loan (oracle := a.oracle) idx body plain hit ok.2.1
  | done hit shape _ _ _ =>
    rw [top,effectAt,found] at hit
    exact loan (oracle := a.oracle) idx body plain hit shape

#print axioms loan
#print axioms reached
end Makoto.S1.HostReserve.Projected.Edge
