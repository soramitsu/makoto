import HostTypedExposedOrder
import HostTypedSingleSource

/-! Every clause has a unique, true result in the guarded relation.
    Preserve the original contract for all ordinary clauses. -/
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

variable {w : Goal.View} {cs : List Clause} {c : Clause} {f : Func}
    {obs : Machine.Obs} {req : HostBox.Request obs}
    {out : Raw.Full.Answer Raw.Window (HostBox.Memory obs) Raw.Full.Value}

def Holds (p : Schema.Program) (r : Table) (w : Goal.View) (cs : List Clause) :=
  ∀ c ∈ cs, ∀ z, ReadsAs p (interpretation p r) w (Exposed.expression c.prop) z ↔ z = .bool true

theorem ordinary (all : Evaluations.HoldsTrue p r w cs) (mem : c ∈ cs)
    (plain : Refinements.ordinary c.prop = true) (z : Goal.Image) :
    ReadsAs p (interpretation p r) w (Exposed.expression c.prop) z ↔ z = .bool true := by
  unfold Exposed.expression
  rw [if_pos plain]
  exact all c mem plain z

theorem singleton {e : Schema.Spec} (ok : ReadsAs p (interpretation p r) w e (.bool true))
    (z : Goal.Image) : ReadsAs p (interpretation p r) w e z ↔ z = .bool true :=
  ⟨fun h => Specifications.Bounds.determined h ok,fun eq => eq.symm ▸ ok⟩

theorem initial (typed : TypedReturn p r req f out)
    (pre : Refinements.Precondition (interpretation p r) p f req.args)
    (all : Evaluations.HoldsTrue p r (Specifications.Bounds.before req.args) f.requires) :
    Holds p r (Specifications.Bounds.before req.args) f.requires := by
  intro c mem
  by_cases plain : Refinements.ordinary c.prop = true
  · exact ordinary all mem plain
  have valid := pre.2 c mem
  have check := typed.2.1 c mem
  rw [if_neg plain] at valid check
  obtain ⟨arg,found,_,_,read⟩ := check
  exact singleton (Exposed.localOrder valid.1 plain (by simp [Specifications.Bounds.before,Goal.inputs,found]) read)

theorem final {vs : List Raw.Full.Value} {st : Store} {v : Raw.Full.Value}
    (post : Refinements.Postcondition (interpretation p r) p f vs st v)
    (all : Evaluations.HoldsTrue p r (Specifications.Bounds.after f vs st v) f.ensures) :
    Holds p r (Specifications.Bounds.after f vs st v) f.ensures := by
  intro c mem
  by_cases plain : Refinements.ordinary c.prop = true
  · exact ordinary all mem plain
  have check := post c mem
  rw [if_neg plain] at check
  rcases check with ⟨shape,access,_,read⟩ | ⟨shape,_,read⟩
  · exact singleton (Exposed.localOrder shape plain (by simp [Specifications.Bounds.after,Goal.finals,access]) read)
  exact singleton (Exposed.resultOrder shape plain rfl read)

#print axioms ordinary
#print axioms singleton
#print axioms initial
#print axioms final
end Uniform
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
