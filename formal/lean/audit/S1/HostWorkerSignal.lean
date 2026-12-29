import HostCellContinuousTail

/-! Check the actual unpark call after the worker has incremented the
    counter. Keep the notification separate from the two drops and
    both returns. It can take effect before the worker retires. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

def site (c : Config) : Bool :=
  match c.live.stack with
  | .block win :: _ =>
    match Raw.machine.fetch win with
    | some (⟨.Call none (.Fn 38) [.Value (.Copy 3)] [],56,_⟩,_) => true
    | _ => false
  | _ => false

def recipient (m : Mem) : Bool :=
  match readOperand m.calls.live.store (.Copy 3) with
  | some (.node (.number i .U64) [],_) => i == 1
  | _ => false

def posted (p : Schema.Program) (b : Raw.Budget) (w : Start) : Option (Config × Mem) := do
  guard (w.ctrl.live.fid == 7 && place Raw.machine w.ctrl.live.stack == 53 &&
    (store w).locals[3]? == some (number 1 .U64) && EchoClose.accepts p)
  let f ← p.fns[7]?
  let (c,m) ← run p f b 3 w.ctrl w.data.host
  guard (c.live.fid == 7 && site c && recipient m && (p.fns[38]?).any EchoClose.unpark)
  let e := Raw.step Raw.machine p b {} c
  guard (e.status == .running && e.state.ticks == w.ctrl.ticks+4 &&
    decide (e.state.ticks ≤ b.steps))
  return (e.state,m)

structure Posted (p : Schema.Program) (b : Raw.Budget) (w : Start) (z : Config) (m : Mem) : Prop where
  worker : w.ctrl.live.fid = 7
  origin : (store w).locals[3]? = some (number 1 .U64)
  checked : EchoClose.accepts p = true
  reaches : ∃ f c, p.fns[7]? = some f ∧ Path p f b 3 w.ctrl w.data.host c m ∧
    c.live.fid = 7 ∧ (∃ win rest next sp, c.live.stack = .block win :: rest ∧
      Raw.machine.fetch win = some (⟨EchoClose.notify,56,sp⟩,next)) ∧
    (Raw.step Raw.machine p b {} c).status = .running ∧
    (Raw.step Raw.machine p b {} c).state = z
  chosen : ∃ t, readOperand m.calls.live.store (.Copy 3) = some (number 1 .U64,t)
  operation : ∃ g, p.fns[38]? = some g ∧ EchoClose.unpark g = true ∧
    g.body = none ∧ g.intrinsic = some (.Sync .TaskUnpark)
  ticks : z.ticks = w.ctrl.ticks+4
  room : z.ticks ≤ b.steps

theorem issued (ok : posted p b w = some (z,m)) : Posted p b w z m := by
  simp only [posted,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨⟨⟨fid,_⟩,id⟩,valid⟩,f,slot,c,_,path,_,⟨⟨⟨at7,hit⟩,got⟩,g,decl,op⟩,
    _,⟨⟨status,cost⟩,room⟩,rfl,rfl⟩ := ok
  refine ⟨fid,id,valid,⟨f,c,slot,traced path,at7,?_,status,rfl⟩,?_,⟨g,decl,op,?_⟩,cost,room⟩
  · unfold site at hit
    split at hit <;> try contradiction
    rename_i win rest stack
    split at hit <;> try contradiction
    exact ⟨win,rest,_,_,stack,by assumption⟩
  · unfold recipient at got
    split at got <;> try contradiction
    rename_i i t read
    cases beq_iff_eq.mp got
    exact ⟨t,read⟩
  unfold EchoClose.unpark at op
  split at op <;> try contradiction
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at op
  exact ⟨op.1.1.1.1.2,by assumption⟩


#print axioms issued
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
