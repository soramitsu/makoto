import HostProjectedAllPostsAnswers
import HostTypedEntrySource

/-! Use the decoded specification table to decide the caller’s
    preconditions before considering any execution. The recursive tables
    need only the separate transfer of input clauses proved here. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes : List UInt8} {code : Raw.Block} {args : List Value} {m : Goal.Meaning}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair

def Transports (p : Schema.Program) (table : Table) (m : Goal.Meaning) :=
  Goal.Follows p m ∧ ∀ (i : Nat) f code args,
    p.fns[i]? = some f → f.body = some code →
    Refinements.Precondition (interpretation p table) p f args →
    Refinements.Precondition m p f args

theorem transport (ok : windows bytes = some (p,t,ids,fid,table)) :
    ∃ m, Transports p table m := by
  obtain ⟨_,checks,_,_⟩ := decided.mp ok
  obtain ⟨_,_,_,model,_,_,_,_,roots,_⟩ := Goal.Carriers.Live.package ok
  by_cases plainTable : table = .acyclic
  · subst table
    have typed := (Specifications.Demands.Typed.Roots.inspected roots).1
    have demands := (Specifications.Demands.Typed.inspected typed).1
    have bounds := (Specifications.Demands.inspected demands).1
    have specs := (Specifications.Bounds.inspected bounds).1
    have defs := (Goal.WindowsMeaning.inspected (Specifications.inspected specs).1).2.1
    exact ⟨interpretation p .acyclic,Goal.WindowsMeaning.Bounded.acyclic defs,fun _ _ _ _ _ _ pre => pre⟩
  have bounded := (Bool.and_eq_true_iff.mp checks).1
  have strict := (Bool.and_eq_true_iff.mp bounded).1
  have views := (Bool.and_eq_true_iff.mp strict).1
  have both := (Bool.and_eq_true_iff.mp views).1
  have scan := (Bool.and_eq_true_iff.mp both).1
  obtain ⟨n,law⟩ := model
  refine ⟨n,law,?_⟩
  intro j g block vs idx has pre
  have body := Execution.atBody scan plainTable idx has
  have plain := Execution.requires body _ n (Refinements.pre pre)
  refine ⟨pre.1,?_⟩
  intro c mem
  have prior := pre.2 c mem
  split
  · exact plain.2 c mem
  · rename_i other
    rwa [if_neg other] at prior

theorem entry (ok : windows bytes = some (p,t,ids,fid,table)) :
    Uniform.Boundary p table ∧ Uniform.Truth p table := by
  obtain ⟨programOK,calls,_,_⟩ := decided.mp ok
  exact ⟨Uniform.boundary programOK calls,
    (Uniform.generated programOK calls (coreRows ok).2).2.2⟩

#print axioms transport
#print axioms entry
end Makoto.S1.HostReserve.Projected.OrdinaryBodies
