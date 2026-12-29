import HostWorkerSignal

/-! Run the continuation of a posted notification on the same clock.
    Check both local releases and both unit returns. Failure to retire
    is separate from failure to send the notification. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {w : Start} {c z : Config} {m : Mem}

def retire (p : Schema.Program) (b : Raw.Budget) (w : Start) (c : Config) (m : Mem) :
    Option Config := do
  let f ← p.fns[7]?
  let (y,u) ← run p f b 1 c m
  let slots ← WorkerTurn.release f w.aux
  guard ((slots 1).isNone && (slots 2).isNone)
  let v ← drops p b y
  let (a,t) ← run p f b 1 v u
  let z ← exit p f b a t
  guard (z.ticks == c.ticks+4 && decide (z.ticks ≤ b.steps))
  return z

def finish (p : Schema.Program) (b : Raw.Budget) (w : Start) : Option Config := do
  let (c,m) ← posted p b w
  retire p b w c m

variable {y : Config} {u : Mem} {f : Func}

structure Leaves (p : Schema.Program) (b : Raw.Budget) (f : Func) (y : Config)
    (u : Mem) (z : Config) : Prop where
  closure : y.live.fid = 14
  last : y.saved = []
  returns : ∃ d, effectAt Raw.machine eng p f u y.live.stack = .ok d ∧
    d.result = some Raw.Full.unit ∧ eng.shape p f d.data = true ∧
    eng.finish p f d.data Raw.Full.unit = true ∧
    (Raw.step Raw.machine p b d.advice y).status = .returned ∧
    z = (Raw.step Raw.machine p b d.advice y).state

theorem leaves (last : exit p f b y u = some z) : Leaves p b f y u z := by
  unfold exit at last
  split at last <;> try contradiction
  split at last <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,beq_iff_eq,
    List.isEmpty_iff] at last
  obtain ⟨_,⟨⟨fid,no⟩,_⟩,last⟩ := last
  split at last <;> try contradiction
  rename_i m' a value data
  simp only [Option.bind_eq_some_iff,Calls.guarded] at last
  obtain ⟨_,⟨⟨rfl,shape⟩,valid⟩,last⟩ := last
  split at last <;> try contradiction
  rename_i done
  cases last
  exact ⟨fid,no,⟨m',a,some Raw.Full.unit⟩,data,rfl,shape,valid,done,rfl⟩

structure Retired (p : Schema.Program) (b : Raw.Budget) (w : Start)
    (c : Config) (m : Mem) (z : Config) : Prop where
  suffix : ∃ f y u slots v a t,
    p.fns[7]? = some f ∧ Path p f b 1 c m y u ∧
    WorkerTurn.release f w.aux = some slots ∧ slots 1 = none ∧ slots 2 = none ∧
    drops p b y = some v ∧ Path p f b 1 v u a t ∧ Leaves p b f a t z
  cost : z.ticks = c.ticks+4
  paid : z.ticks ≤ b.steps

theorem retired (ok : retire p b w c m = some z) : Retired p b w c m z := by
  simp only [retire,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Prod.exists,
    Option.pure_def,Option.some.injEq,Option.isNone_iff_eq_none] at ok
  obtain ⟨f,slot,y,u,start,slots,release,_,⟨one,two⟩,v,drop,a,t,pop,_,last,
    _,⟨cost,paid⟩,rfl⟩ := ok
  exact ⟨⟨f,y,u,slots,v,a,t,slot,traced start,release,one,two,drop,traced pop,
    leaves last⟩,cost,paid⟩

theorem finished (ok : finish p b w = some z) :
    (∃ c m, Posted p b w c m ∧ Retired p b w c m z) ∧
    z.ticks = w.ctrl.ticks+8 ∧ z.ticks ≤ b.steps := by
  obtain ⟨⟨c,m⟩,sent,last⟩ := Option.bind_eq_some_iff.mp ok
  have ready := issued sent
  have done := retired last
  exact ⟨⟨c,m,ready,done⟩,by rw [done.cost,ready.ticks,Nat.add_assoc],done.paid⟩

theorem cutoff (ok : posted p b w = some (c,m)) (short : b.steps < w.ctrl.ticks+8) :
    Posted p b w c m ∧ finish p b w = none := by
  refine ⟨issued ok,?_⟩
  cases h : finish p b w with
  | none => rfl
  | some z =>
    obtain ⟨_,ticks,room⟩ := finished h
    omega


#print axioms leaves
#print axioms retired
#print axioms finished
#print axioms cutoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal
