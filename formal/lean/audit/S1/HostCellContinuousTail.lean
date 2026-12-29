import HostCellContinuousSearch

/-! Consume the worker's two local references, execute both actual
    unit returns and retain the final Core clock. The quiet branch
    requires the waiter to be zero. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

def drops (p : Schema.Program) (total : Raw.Budget) (c : Config) : Option Config := do
  let .block win :: [] := c.live.stack | none
  let some (⟨.Drop ⟨2,[]⟩,57,_⟩,u) := Raw.machine.fetch win | none
  let some (⟨.Drop ⟨1,[]⟩,58,_⟩,v) := Raw.machine.fetch u | none
  let some (⟨.Return none,59,_⟩,_) := Raw.machine.fetch v | none
  EchoStart.run p total [{},{}] c

def exit (p : Schema.Program) (f : Func) (b : Raw.Budget) (c : Config) (m : Mem) :
    Option Config := do
  let .block win :: [] := c.live.stack | none
  let some (⟨.Return none,_,_⟩,_) := Raw.machine.fetch win | none
  guard (c.live.fid == 14 && c.saved.isEmpty && aligned b c m)
  let .ok ⟨u,d,some v⟩ := effectAt Raw.machine eng p f m c.live.stack | none
  guard (v == Raw.Full.unit && eng.shape p f u && eng.finish p f u v)
  let e := Raw.step Raw.machine p b d c
  let .returned := e.status | none
  return e.state

def endAt (p : Schema.Program) (b : Raw.Budget) (w : Start) : Option Config := do
  let f ← p.fns[7]?
  guard (EchoClose.accepts p && w.ctrl.live.fid == 7 &&
    place Raw.machine w.ctrl.live.stack == 53 &&
    (store w).locals[3]? == some (number 0 .U64))
  let (c,m) ← run p f b 4 w.ctrl w.data.host
  let _ ← WorkerTurn.release f w.aux
  let v ← drops p b c
  let (y,u) ← run p f b 1 v m
  let z ← exit p f b y u
  guard (z.ticks == w.ctrl.ticks+7 && z.ticks ≤ b.steps)
  return z

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {z : Config}

theorem returned (ok : endAt p b w = some z) :
    EchoClose.accepts p = true ∧ (store w).locals[3]? = some (number 0 .U64) ∧
    z.ticks = w.ctrl.ticks + 7 ∧ z.ticks ≤ b.steps ∧
    ∃ f c m v y u slots,
      p.fns[7]? = some f ∧ Path p f b 4 w.ctrl w.data.host c m ∧
      WorkerTurn.release f w.aux = some slots ∧ drops p b c = some v ∧
      Path p f b 1 v m y u ∧ y.live.fid = 14 ∧ y.saved = [] ∧
      ∃ d, effectAt Raw.machine eng p f u y.live.stack = .ok d ∧
        d.result = some Raw.Full.unit ∧ eng.shape p f d.data = true ∧
        eng.finish p f d.data Raw.Full.unit = true ∧
        (Raw.step Raw.machine p b d.advice y).status = .returned ∧
        z = (Raw.step Raw.machine p b d.advice y).state := by
  simp only [endAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq,decide_eq_true_eq] at ok
  obtain ⟨f,slot,_,⟨⟨⟨close,_⟩,_⟩,zero⟩,c,m,start,slots,cleared,v,drop,y,u,back,_,last,_,⟨time,bound⟩,rfl⟩ := ok
  refine ⟨close,zero,time,bound,f,c,m,v,y,u,slots,slot,traced start,cleared,drop,traced back,?_⟩
  unfold exit at last
  split at last <;> try contradiction
  split at last <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,beq_iff_eq,
    List.isEmpty_iff] at last
  obtain ⟨_,⟨⟨fid,no⟩,_⟩,last⟩ := last
  split at last <;> try contradiction
  rename_i m' a value data
  simp only [Option.bind_eq_some_iff,Calls.guarded] at last
  obtain ⟨_,⟨⟨rfl,shape⟩,finish⟩,last⟩ := last
  split at last <;> try contradiction
  rename_i returned
  cases last
  exact ⟨fid,no,⟨m',a,some Raw.Full.unit⟩,data,rfl,shape,finish,returned,rfl⟩

#print axioms returned

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
