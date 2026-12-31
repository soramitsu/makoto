import HostTypedExposedSource
import HostTypedStrictNestedPath

/-! All calls in a clause, including those in an old view. From any
    selected root the checked domain extends through the body graph.
    The source theorem does not take a receipt as a hypothesis. -/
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

namespace Uniform
open Specifications.Bounds

open Specifications.Demands.Typed
open Specifications.Demands.Typed.Strict

def Paths (p : Schema.Program) (r : Table) (v : Goal.View) (e : Schema.Spec) :=
  ∃ labels, Strict.inventory e = some labels ∧ ∀ s ∈ labels,
    Strict.Live p r v s ∧ (Strict.Active p r v s → ∀ u,
      Nested.Path p r (Nested.start p r v s) u →
      Nested.Checked p r u.site u.values ∧ Acc (Nested.Child p r) u)

def AllPaths (p : Schema.Program) (r : Table) (v : Goal.View) (cs : List Clause) :=
  ∀ c ∈ cs, ∀ bound, Paths p r {v with bound} c.prop ∧
    Paths p r {v with cur := v.old, bound} c.prop

theorem paths {v : Goal.View} {e : Schema.Spec} (ok : Nested.check bs ids = some (p,r))
    (valid : Strict.Checked p r v e) : Paths p r v e := by
  obtain ⟨labels,seen,_,live⟩ := valid
  exact ⟨labels,seen,fun s mem => ⟨live s mem,fun active _ path =>
    Nested.reachable ok (live s mem) active path⟩⟩

def Calls (p : Schema.Program) (r : Table) : Prop :=
  ∀ {obs : Machine.Obs} (req : HostBox.Request obs) f code,
    p.fns[req.fid]? = some f → f.body = some code → Static.Admissible p f req.args →
    Refinements.Precondition (interpretation p r) p f req.args →
    AllPaths p r (Specifications.Bounds.before req.args) f.requires ∧
    ∀ out, HostReserve.enter p req = .success out →
      AllPaths p r (Specifications.Bounds.after f req.args out.memory.host.calls.live.store out.value) f.ensures

theorem closure (ok : Nested.check bs ids = some (p,r)) : Calls p r := by
  have valid := (Nested.inspected ok).1
  intro obs req f code idx has good pre
  constructor
  · intro c mem bound
    have both := Strict.precondition valid idx has good pre mem bound
    exact ⟨paths ok both.1,paths ok both.2⟩
  intro out run c mem bound
  have both := Strict.postcondition valid idx has good pre run mem bound
  exact ⟨paths ok both.1,paths ok both.2⟩

theorem source (ok : program bs depth budget n = some (p,t,ids,fid,r))
    (checks : Evaluations.calls p r ids = true)
    (scan : (Nested.check bs ids).isSome = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧ Calls p r ∧
    (Generated.AllGoals p t → Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r) := by
  obtain ⟨⟨q,s⟩,hit⟩ := Option.isSome_iff_exists.mp scan
  have same := (Specifications.Demands.Typed.inspected (Nested.typed hit)).1
  cases Option.some.inj (same.symm.trans (Evaluations.inspected ok checks))
  obtain ⟨unique,_,made,_⟩ := Evaluations.source ok checks
  exact ⟨unique,made,closure hit,generated ok checks⟩

open CoreVC.Native
theorem checked {target : Single.Target} {file : Bytes} {rows : List Bytes} {h : Ofuda.Files.Ledger}
    (ok : Single.check target bs prelude file rows depth budget n = some (p,t,ids,fid,r,h))
    (scan : (Nested.check bs ids).isSome = true) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ServiceRows.generate p = some t ∧
    Generated.AllGoals p t ∧ Calls p r ∧ Enforced bs p t ids fid r ∧ Returns p r ∧ Truth p r := by
  obtain ⟨read,checks,_⟩ := Single.checked.mp ok
  obtain ⟨same,made,calls,prove⟩ := source read checks scan
  have goals := (release ok).2.2.1
  exact ⟨same,made,goals,calls,prove goals⟩

#print axioms paths
#print axioms closure
#print axioms source
#print axioms checked
end Uniform
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
