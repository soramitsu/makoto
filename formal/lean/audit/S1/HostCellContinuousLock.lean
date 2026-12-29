import HostCellContinuousStep

/-! Capture site 47 from the actual cursor reached by a checked
    worker path. Both time and depth are taken from that cursor.
    Runtime lock payloads are read only when the scheduler fires. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

open Nested.After.PostCount (allowance)
open EchoLock (Request)

structure Lock where
  node : Start
  request : Request
  parent : Config

def inspect (p : Schema.Program) (total : Raw.Budget) (n : Nat) (w : Start) : Option Lock := do
  let f ← p.fns[7]?
  guard (w.ctrl.live.fid == 7 && EchoLock.Record.recognized p)
  let (c,m) ← run p f total n w.ctrl w.data.host
  let .block cur :: tail := c.live.stack | none
  let (stmt,next) ← Raw.machine.fetch cur
  guard (c.live.fid == 7 && c.ticks + 27 ≤ total.steps && c.saved.length + 3 ≤ total.depth)
  let q := Buffer.update w c m
  let req ← EchoLock.capture p stmt (Buffer.handles q)
  return ⟨q,req,EchoLock.suspended c next tail⟩

structure Reached (p : Schema.Program) (total : Raw.Budget) (n : Nat) (w : Start) (d : Lock) : Prop where
  worker : w.ctrl.live.fid = 7
  path : ∃ f, p.fns[7]? = some f ∧ Path p f total n w.ctrl w.data.host d.node.ctrl d.node.data.host
  arrived : d.node.ctrl.live.fid = 7
  held : d.node.aux = w.aux
  site : ∃ cur tail stmt next, d.node.ctrl.live.stack = .block cur :: tail ∧
    Raw.machine.fetch cur = some (stmt,next) ∧ stmt = ⟨EchoLock.kind,47,stmt.span⟩ ∧
    EchoLock.capture p stmt (Buffer.handles d.node) = some d.request ∧
    d.parent = EchoLock.suspended d.node.ctrl next tail
  clock : d.parent.ticks = d.node.ctrl.ticks + 1
  depth : 2 ≤ (allowance total d.node).depth
  time : 26 ≤ (allowance total d.node).steps
  budget : EchoLock.Context.budget d.parent (allowance total d.node) = total
  recognized : EchoLock.Record.recognized p = true

variable {p : Schema.Program} {total : Raw.Budget} {n : Nat} {w : Start} {d : Lock}

theorem reached (ok : inspect p total n w = some d) : Reached p total n w d := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨f,slot,_,⟨here,decl⟩,c,m,ran,go⟩ := ok
  split at go <;> try contradiction
  rename_i cur tail top
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.some.injEq,decide_eq_true_eq] at go
  obtain ⟨stmt,next,found,_,⟨⟨atSite,time⟩,depth⟩,req,capture,rfl⟩ := go
  refine ⟨here,⟨f,slot,traced ran⟩,atSite,rfl,
    ⟨cur,tail,stmt,next,top,found,(EchoLock.captured capture).2.1,capture,rfl⟩,rfl,?_,?_,?_,decl⟩
  · change 2 ≤ total.depth - (c.saved.length + 1)
    omega
  · change 26 ≤ total.steps - (c.ticks + 1)
    omega
  · cases total
    simp only [allowance,EchoLock.Context.budget,EchoLock.suspended,Buffer.update,Raw.Budget.mk.injEq]
    simp only at time depth
    constructor <;> omega

#print axioms reached

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
