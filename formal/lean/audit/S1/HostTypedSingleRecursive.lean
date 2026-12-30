import HostTypedSinglePosition
import HostTypedDemandRoots

/-! The recursive domain check may be run separately on the same
    bytes. It cannot choose a different program or interpretation.
    A paired qualification and an individual release yield the
    same termination result at the original calls. -/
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

namespace Single
open CoreVC.Native
variable {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}

open Specifications.Demands.Typed

def Recursive (p : Schema.Program) (r : Table) : Prop :=
  (∀ (i : Nat) g, p.specFns[i]? = some g →
    ∃ ds : List Goal.Image, ds.length = g.params.length ∧
      Specifications.Demands.Typed.Ready p i g ds ∧
      Specifications.Demands.Application p (interpretation p r) i ds) ∧
  ∀ {obs : HostLive.Machine.Obs} (req : HostBox.Request obs) f code,
    p.fns[req.fid]? = some f → f.body = some code → Static.Admissible p f req.args →
    Refinements.Precondition (interpretation p r) p f req.args →
    (∀ c ∈ f.requires, Roots.Starts p (interpretation p r)
      (Specifications.Bounds.before req.args) c.prop) ∧
    ∀ out, HostReserve.enter p req = .success out → ∀ c ∈ f.ensures,
      Roots.Starts p (interpretation p r)
        (Specifications.Bounds.after f req.args out.memory.host.calls.live.store out.value) c.prop

theorem recursion (read : program bs depth budget n = some (p,t,ids,fid,r))
    (calls : Evaluations.calls p r ids = true) (scan : (Roots.check bs ids).isSome = true) :
    Roots.check bs ids = some (p,r) ∧ Recursive p r := by
  obtain ⟨⟨q,s⟩,hit⟩ := Option.isSome_iff_exists.mp scan
  have typed := (Roots.inspected hit).1
  have same := (Specifications.Demands.Typed.inspected typed).1
  cases Option.some.inj (same.symm.trans (Evaluations.inspected read calls))
  refine ⟨hit,fun _ _ idx => Specifications.Demands.Typed.inhabited typed idx,?_⟩
  intro obs req f code idx has good pre
  exact ⟨fun _ mem => Roots.precondition hit idx has good pre mem,
    fun _ run _ mem => Roots.postcondition hit idx has good pre run mem⟩

theorem recursive {target : Target}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h))
    (scan : (Roots.check bs ids).isSome = true) :
    Recursive p r ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Evaluations.Truth p r := by
  obtain ⟨read,calls,_⟩ := checked.mp ok
  obtain ⟨_,_,_,_,_,_,_,_,_,result⟩ := source ok
  exact ⟨(recursion read calls scan).2,result⟩

theorem paired
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (calls : Evaluations.calls p r ids = true) (scan : (Roots.check bs ids).isSome = true) :
    Single.check .x64 bs prelude xf xs depth budget n = some (p,t,ids,fid,r,x) ∧
    Single.check .arm64 bs prelude yf ys depth budget n = some (p,t,ids,fid,r,y) ∧
    Recursive p r ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Evaluations.Truth p r := by
  obtain ⟨x64,arm⟩ := separate ok calls
  exact ⟨x64,arm,recursive arm scan⟩

#print axioms recursion
#print axioms recursive
#print axioms paired
end Single
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
