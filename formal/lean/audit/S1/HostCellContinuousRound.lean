import HostCellContinuousTail

/-! Continue from each resumed worker, recomputing its next shared
    instruction. A worker's path is measured under one total budget
    and a single immutable starting tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

namespace Rounds

def action (p : Schema.Program) (b : Raw.Budget) (w : Start) : Act :=
  match locate p b w with
  | some (.lock n) => dispatch p b n w
  | some (.add n) => match counter p b n w with
    | some d => .atomic 2 3 (EchoCounter.op .service d.k)
    | none => .fault .invalid
  | some .retire => if (endAt p b w).isSome then .ret Raw.Full.unit else .fault .invalid
  | none => .fault .invalid

def model (p : Schema.Program) (b : Raw.Budget) : Mutex.Machine where
  dispatch := action p b
  wrap _ := AtomicWords.add

def next (p : Schema.Program) (b : Raw.Budget) (a : Table) : Option Table := do
  let .live 14 w ← a.tasks.read 2 | none
  match ← locate p b w with
  | .lock n => applyAt p b n a 2
  | .add n =>
    let d ← counter p b n w
    let .node (.number x .U64) [] ← Tasks.Selection.readCell a 2 .atomic 3 | none
    guard (Raw.Data.inRange .U64 x)
    return EchoCounter.after a 2 14 2 3 .service d.k x
  | .retire =>
    let _ ← endAt p b w
    return {a with tasks := a.tasks.put 2 (some (.done 14 Raw.Full.unit))}

def trace (p : Schema.Program) (b : Raw.Budget) : Nat → Table → Option Table
  | 0,a => some a
  | n+1,a => (next p b a).bind (trace p b n)


theorem append (p : Schema.Program) (b : Raw.Budget) (m n : Nat) (a : Table) :
    trace p b (m+n) a = (trace p b m a).bind (trace p b n) := by
  induction m generalizing a with
  | zero => simp [trace]
  | succ m ih =>
    rw [Nat.succ_add,trace,trace]
    cases next p b a with
    | none => rfl
    | some v => exact ih v

#print axioms append
end Rounds

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous
