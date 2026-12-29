import HostCellContinuousProgram

/-! Find the next shared instruction without presupposing a frame
    length. The result is only a candidate count. The action checker
    replays the entire prefix with the actual task and budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

inductive Plan where
  | lock (n : Nat)
  | add (n : Nat)
  | retire

def find (p : Schema.Program) (f : Func) (b : Raw.Budget) :
    Nat → Nat → Config → Mem → Option Plan
  | 0,_,_,_ => none
  | fuel+1,n,c,m => do
    guard (!spent Raw.machine b c)
    if c.live.fid == 7 then
      match place Raw.machine c.live.stack with
      | 47 => return .lock n
      | 52 => return .add n
      | 53 => return .retire
      | _ => pure ()
    let .ok ⟨u,d,none⟩ := effectAt Raw.machine eng p f m c.live.stack | none
    let e := Raw.step Raw.machine p b d c
    let .running := e.status | none
    find p f b fuel (n+1) e.state u

def locate (p : Schema.Program) (b : Raw.Budget) (w : Start) : Option Plan := do
  let f ← p.fns[7]?
  find p f b (Raw.rank b w.ctrl+1) 0 w.ctrl w.data.host

structure Counter where
  before : Start
  after : Config

def Counter.k (d : Counter) := WorkerTurn.save d.before d.after d.before.data.host

def counter (p : Schema.Program) (total : Raw.Budget) (n : Nat) (w : Start) : Option Counter := do
  let f ← p.fns[7]?
  guard (w.ctrl.live.fid == 7 && EchoClose.accepts p)
  let some (.shared (.atomic 2)) := w.aux 2 | none
  let (c,m) ← run p f total n w.ctrl w.data.host
  let .block cur :: _ := c.live.stack | none
  let (stmt,_) ← Raw.machine.fetch cur
  guard (c.live.fid == 7 && !spent Raw.machine total c && (w.aux 35).isNone &&
    (m.calls.live.store.locals[35]? == some Raw.Full.empty))
  let some .service := EchoCounter.recognize stmt | none
  let e := Raw.step Raw.machine p total {} c
  let .running := e.status | none
  guard (e.state.ticks == c.ticks+1)
  return ⟨Buffer.update w c m,e.state⟩

variable {p : Schema.Program} {total : Raw.Budget} {n : Nat} {d : Counter} {w : Start}

theorem located (ok : counter p total n w = some d) :
    EchoClose.accepts p = true ∧ w.aux 2 = some (.shared (.atomic 2)) ∧
    ∃ f cur tail stmt next,
      p.fns[7]? = some f ∧ Path p f total n w.ctrl w.data.host d.before.ctrl d.before.data.host ∧
      d.before.ctrl.live.stack = .block cur :: tail ∧ Raw.machine.fetch cur = some (stmt,next) ∧
      EchoCounter.recognize stmt = some .service ∧
      (store d.before).locals[35]? = some Raw.Full.empty ∧ d.before.aux 35 = none ∧
      (Raw.step Raw.machine p total {} d.before.ctrl).status = .running ∧
      d.after = (Raw.step Raw.machine p total {} d.before.ctrl).state ∧
      d.after.ticks = d.before.ctrl.ticks+1 ∧ d.after.ticks ≤ total.steps := by
  simp only [counter,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨f,slot,_,⟨_,code⟩,go⟩ := ok
  split at go <;> try contradiction
  rename_i aux
  simp only [Option.bind_eq_some_iff,Prod.exists] at go
  obtain ⟨c,m,ran,done⟩ := go
  split at done <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq,
    Option.isNone_iff_eq_none] at done
  obtain ⟨stmt,next,fetch,_,⟨⟨⟨_,enough⟩,blank⟩,empty⟩,done⟩ := done
  split at done <;> try contradiction
  rename_i hit
  split at done <;> try contradiction
  rename_i status
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,tick,rfl⟩ := done
  simp [spent,top,fetch] at enough
  refine ⟨code,aux,f,cur,tail,stmt,next,slot,traced ran,top,fetch,hit,empty,blank,status,rfl,tick,?_⟩
  rw [tick]
  exact enough

#print axioms located

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
