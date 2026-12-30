import HostTypedReadCases
import HostTypedIndexed

/-! As a consequence of the source rule, every ordinary clause
    evaluates to true in the guarded relation. No evaluation using
    a different result is possible. Five field refinements retain
    their dedicated interpretation in TypedReturn. -/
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

namespace Evaluations

def BeforeCall (p : Schema.Program) (r : Table) : Prop :=
  ∀ (i : Nat) f code args, p.fns[i]? = some f → f.body = some code →
    Static.Admissible p f args → Specifications.Bounds.Ordered p (interpretation p r)
      (Specifications.Bounds.before args) f.requires

def AfterCall (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : HostLive.Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    Refinements.Precondition (interpretation p r) p f a.args →
    HostReserve.enter p a = .success out →
    Specifications.Bounds.Ordered p (interpretation p r)
      (Specifications.Bounds.after f a.args out.memory.host.calls.live.store out.value) f.ensures

def HoldsTrue (p : Schema.Program) (r : Table) (v : Goal.View) (cs : List Clause) :=
  ∀ c ∈ cs, Refinements.ordinary c.prop = true →
    ∀ x, Specifications.Bounds.ReadsAs p (interpretation p r) v c.prop x ↔ x = .bool true

def Truth (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : HostLive.Machine.Obs} (a : HostBox.Request obs) f code out,
    p.fns[a.fid]? = some f → f.body = some code → Static.Admissible p f a.args →
    Refinements.Precondition (interpretation p r) p f a.args →
    HostReserve.enter p a = .success out →
    HoldsTrue p r (Specifications.Bounds.before a.args) f.requires ∧
    HoldsTrue p r (Specifications.Bounds.after f a.args out.memory.host.calls.live.store out.value) f.ensures

theorem claim {v : Goal.View} {e : Spec} {scope : Specifications.Scope}
    (safe : Specifications.Bounds.Safe p (interpretation p r) v e) (typed : Specifications.Verified p r scope v e)
    (z : Goal.Image) : Specifications.Bounds.ReadsAs p (interpretation p r) v e z ↔ z = .bool true := by
  have yes := typed.2.2.2.2
  constructor
  · exact fun hit => (Specifications.Bounds.agrees hit).trans yes
  intro eq
  rw [eq,←yes]
  exact Specifications.Bounds.evaluated safe

theorem trueAtReturn (typed : Returns p r) (reads : Reads p r) : Truth p r := by
  intro obs a f code out idx has good pre run
  have result := typed a f code out idx has good pre run
  have safe := reads a f code out idx has good pre run
  constructor
  · intro c mem plain
    have yes := result.2.1 c mem
    rw [if_pos plain] at yes
    exact claim (safe.1 c mem) yes
  intro c mem plain
  have yes := result.2.2 c mem
  rw [if_pos plain] at yes
  exact claim (safe.2 c mem) yes

theorem fromProgram (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : indexed p r ids = true) :
    BeforeCall p r ∧ AfterCall p r ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r) := by
  obtain ⟨_,_,_,_,_,_,all⟩ := indexedProgram ok checks
  simp only [indexed,scans,contracts,Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨exec,strict⟩,_⟩,spec⟩,valid⟩ := checks
  have read := sourceContractsIff.mpr ⟨runProgramIff.mpr ⟨ok,exec⟩,strict⟩
  have checked := readCheck read spec valid
  refine ⟨fun _ _ _ _ idx has good => Specifications.Bounds.arguments checked idx has good,
    fun {_} _ _ _ _ idx has good pre run => Specifications.Bounds.outputs checked idx has good pre run,?_⟩
  intro goals
  obtain ⟨proved,returns,reads⟩ := all goals
  exact ⟨proved,returns,trueAtReturn returns reads⟩

theorem fromRelease
    (ok : checkedRelease bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid,r))
    (checks : indexed p r ids = true) :
    BeforeCall p r ∧ AfterCall p r ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r := by
  obtain ⟨read,goals,_⟩ := checkedSource ok
  obtain ⟨entry,exit,proved⟩ := fromProgram read checks
  exact ⟨entry,exit,proved goals⟩

#print axioms claim
#print axioms trueAtReturn
#print axioms fromProgram
#print axioms fromRelease
end Evaluations
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
