import HostTypedLifetime
import HostTypedSpecVerified

/-! Recover every contract clause from the checked program and a
    successful call. The caller supplies admissible arguments and
    preconditions, but no postcondition or valuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

theorem oneTable (ok : Lifetime bs p t ids fid r) :
    ∃ d, Typed.Clock.Package.Fields (interpretation p r) bs p ids d := by
  rcases ok.2.2 with ⟨_,all⟩ | ⟨_,_,_,service⟩
  · let d := relative (Observation.family (reference p (fun _ _ => true) 0 19 Raw.EchoBudget.worker))
    exact ⟨d,(all d).2.1⟩
  exact ⟨_,(service 19 (Nat.le_refl _) (fun _ _ => true) 0).2.1⟩

theorem specCheck (read : sourceContracts bs depth budget n = some (p,t,ids,fid,r))
    (checked : Specifications.scan p r ids = true) :
    Specifications.check bs ids = some (p,r) := by
  have prog := (runProgramIff.mp (sourceContractsIff.mp read).1).1
  have same := (WindowsMeaning.Bounded.inspected (programIff.mp prog).2.1).1
  simp [Specifications.check,same,checked]
  rfl

open Specifications
variable {obs : HostLive.Machine.Obs} {req : HostBox.Request obs} {f : Func}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value} {code : Raw.Block}

def TypedReturn (p : Schema.Program) (r : Table) (req : HostBox.Request obs)
    (f : Func) (out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value) :=
  let st := out.memory.host.calls.live.store
  Goal.Spans p f req.args st ∧
  (∀ c ∈ f.requires, if Refinements.ordinary c.prop then
      Specifications.Verified p r (Specifications.before f) ⟨Goal.inputs req.args,Goal.inputs req.args,.unit,fun _ => .unit⟩ c.prop
    else ∃ arg, req.args[0]? = some arg ∧ Goal.exclusive f 0 = true ∧
      StatsRefinement.Valid p 2 arg ∧ Refinements.localRead arg c.prop = some true) ∧
  ∀ c ∈ f.ensures, if Refinements.ordinary c.prop then
      Specifications.Verified p r (Specifications.after f)
        ⟨Goal.finals f (Goal.inputs req.args) st,Goal.inputs req.args,Goal.image out.value,fun _ => .unit⟩ c.prop
    else
      (Goal.exclusive f 0 = true ∧ StatsRefinement.Valid p 2 (Goal.slot st 0) ∧
        Refinements.localRead (Goal.slot st 0) c.prop = some true) ∨
      (StatsRefinement.Valid p 2 out.value ∧ StatsConstructor.satisfied out.value c = some true)

theorem contractReturn (read : sourceContracts bs depth budget n = some (p,t,ids,fid,r))
    (loans : LoanLengths.scan p = true) (checked : Specifications.scan p r ids = true)
    (goals : Generated.AllGoals p t)
    (idx : p.fns[req.fid]? = some f) (has : f.body = some code)
    (good : Static.Admissible p f req.args)
    (pre : Refinements.Precondition (interpretation p r) p f req.args)
    (run : HostReserve.enter p req = .success out) : TypedReturn p r req f out := by
  have ok := specCheck read checked
  obtain ⟨_,_,_,_,_,lengths,proved⟩ := lifetimeSource read loans
  obtain ⟨d,fields⟩ := oneTable (proved goals)
  have all := (fields req.next req.fid f code idx has req.args good pre).2 req.input
  have done := (all.1 req.budget obs req.world req.fuel req.oracle req.tape).2.1 out run
  exact ⟨lengths req f code out idx has good run,
    fun _ mem => Specifications.precondition ok idx has good pre mem,
    fun _ mem => Specifications.postcondition ok idx has good run done mem⟩

#print axioms oneTable
#print axioms specCheck
#print axioms contractReturn
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
