import HostTaskCoverageDeclared

/-! An ordinary limit is allowed for safety, but a scheduler fault
    cannot be hidden at a checkpoint. Use the actual byte dispatch,
    handoff, oracle, budget and driver throughout the counterexample. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {p : Schema.Program} {f : Func} {obs : Machine.Obs}
    {a : HostBox.Request obs} {q : Node obs} {rest : Driver obs}
    {bs : List UInt8} {why : Raw.Full.Fault} {limit : Bool}
    {input : HostReserve.VC.Input} {o : Heap.Oracle} {tape : Machine.Tape obs}

variable {drivers : Drivers} {code : Raw.Block} {next : Nat}

def FailedRun (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs)
    (rest : Driver obs) (why : Raw.Full.Fault) : Prop :=
  ∃ q, Dispatch.read bs a = .handoff q ∧
    Tasks.Reachable (machine p a.budget a.oracle rest) (Tasks.initial a.fid q) (.fault why)

theorem failedAction {r : Pool obs} {i tag : Nat} {u : Node obs}
    (start : Dispatch.read bs a = .handoff q)
    (path : Tasks.Reachable (machine p a.budget a.oracle rest)
      (Tasks.initial a.fid q) (.running r))
    (active : r.tasks.read i = some (.live tag u))
    (failure : (machine p a.budget a.oracle rest).dispatch u = .fault why) :
    FailedRun bs p a rest why :=
  ⟨q,start,path.step (.schedule active (by rw [failure]; exact .fault))⟩

variable [Meaning]

theorem FailedRun.notSafe (failure : FailedRun bs p a rest why) :
    ¬ Service.Correct p a f rest (Dispatch.read bs a) := by
  obtain ⟨_,hit,path⟩ := failure
  rw [hit]
  rintro ⟨_,_,h,_,_,safe⟩
  exact (safe _ (h.exactTasks.mpr path)).2.1 why rfl

theorem FailedRun.notValid (failure : FailedRun bs p (actual input o tape) rest why) :
    ¬ Valid bs p input f rest limit := by
  rintro ⟨_,_,_,checked⟩
  have accepted := checked o tape
  have bad := failure.notSafe (f := f)
  obtain ⟨_,hit,_⟩ := failure
  dsimp only at accepted
  rw [hit] at accepted bad
  exact bad accepted.1

theorem FailedRun.notChecked (failure : FailedRun bs p (actual input o tape) rest why)
    (dec : Raw.decodeAll bs = some p) : ¬ Check p input f rest limit :=
  fun checked => failure.notValid (sound dec checked)

theorem FailedRun.notCovered (failure : FailedRun bs p (actual input o tape)
    (drivers obs input) why) (slot : p.fns[input.fid]? = some f)
    (body : f.body = some code) (legal : Static.Admissible p f input.args)
    (pre : Requires p f input.args) (depth : 0 < input.budget.depth) :
    ¬ Correct bs p input.next drivers := by
  intro safe
  exact failure.notValid ((safe _ _ _ slot body _ legal pre input.input).1
    input.budget depth obs input.world input.fuel)

theorem FailedRun.notTable (failure : FailedRun bs p (actual input o tape)
    (drivers obs input) why) (dec : Raw.decodeAll bs = some p)
    (slot : p.fns[input.fid]? = some f) (body : f.body = some code)
    (legal : Static.Admissible p f input.args) (pre : Requires p f input.args)
    (depth : 0 < input.budget.depth) :
    ¬ AllGoals p input.next drivers :=
  fun goals => failure.notCovered slot body legal pre depth (table dec goals)

#print axioms failedAction
#print axioms FailedRun.notSafe
#print axioms FailedRun.notValid
#print axioms FailedRun.notChecked
#print axioms FailedRun.notCovered
#print axioms FailedRun.notTable
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
