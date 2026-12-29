import HostTaskCoverageLimit

/-! The same checked request is admissible under every meaning.
    Any family selecting this residual driver at the root therefore
    misses one required safety instance. This does not constrain
    other drivers or larger parent clocks. -/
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

namespace EchoLimit
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
open Mutex.Accept
variable {yes : Bool}


theorem blocked (ok : inspect bs = some p) :
    (∀ u, Raw.Represents bs u ↔ u = p) ∧
    (∀ yes, Cut bs p yes) ∧
    ∃ f, p.fns[10]? = some f ∧ f.mayDiverge = true ∧ ∀ [m : Meaning],
      Static.Admissible p f [] ∧ @Requires m p f [] ∧
      ∀ allow, ¬ Valid bs p root f (residual p) allow ∧
        ¬ Check p root f (residual p) allow := by
  obtain ⟨dec,cuts,f,_,slot,_,params,req,flag⟩ := inspected ok
  refine ⟨Raw.uniqueAt dec,cuts,f,slot,flag,?_⟩
  intro m
  refine ⟨?_,?_,fun _ => ?_⟩
  · constructor <;> simp [params]
  · simp [Requires,Within,req]
  exact ⟨(cuts false).failed.notValid,(cuts true).failed.notChecked dec⟩

theorem excluded [Meaning] (ok : inspect bs = some p)
    (drivers : Drivers) (same : drivers emptyObs root = residual p) :
    ¬ Correct bs p 0 drivers ∧ ¬ AllGoals p 0 drivers := by
  obtain ⟨dec,cuts,f,body,slot,code,params,req,_⟩ := inspected ok
  have good : Static.Admissible p f [] := by constructor <;> simp [params]
  have legal : Requires p f [] := by simp [Requires,Within,req]
  have failure : FailedRun bs p fixedInput (drivers emptyObs root) .limit := by
    rw [same]
    exact (cuts false).failed
  exact ⟨failure.notCovered (input := root) slot code good legal (by decide),
    failure.notTable (input := root) dec slot code good legal (by decide)⟩

theorem noCertificate (ok : inspect bs = some p)
    (drivers : Drivers) (same : drivers emptyObs root = residual p) :
    ¬ Certified bs p drivers ∧ ¬ Obligations p drivers := by
  constructor
  · rintro ⟨_,⟨m,eqs⟩,proof⟩
    exact (@excluded p bs m ok drivers same).1 ((proof m eqs).2 0)
  · rintro ⟨⟨m,eqs⟩,proof⟩
    exact (@excluded p bs m ok drivers same).2 ((proof m eqs).2 0)

theorem instanceFails (ok : inspect bs = some p) :
    ∃ drivers : Drivers, drivers emptyObs root = residual p ∧
      ¬ Certified bs p drivers ∧ ¬ Obligations p drivers := by
  classical
  let drivers : Drivers := fun obs _ =>
    if h : obs = emptyObs then h.symm ▸ residual p else
      ⟨fun _ => .fault .invalid,fun _ x _ => x⟩
  have same : drivers emptyObs root = residual p := by simp [drivers]
  exact ⟨drivers,same,noCertificate ok drivers same⟩

#print axioms blocked
#print axioms excluded
#print axioms noCertificate
#print axioms instanceFails
end EchoLimit
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage
