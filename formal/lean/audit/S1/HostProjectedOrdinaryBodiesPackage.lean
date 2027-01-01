import HostProjectedOrdinaryBodiesExecution

/-! One model of the valid packet covers every ordinary body.
    Keep the scheduler list explicit, even when a task has no requires
    and no ensures. No ordinary execution is claimed for those slots. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes : List UInt8} {code : Raw.Block} {args : List Raw.Full.Value} {m : Goal.Meaning}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair

def ordinary (p : Schema.Program) (ids : List Nat) :=
  p.fns.zipIdx.filter fun (f,i) => f.body.isSome && decide (i ∉ ids)

theorem member : (f,i) ∈ ordinary p ids ↔
    p.fns[i]? = some f ∧ f.body.isSome = true ∧ i ∉ ids := by
  simp only [ordinary,List.mem_filter,List.mk_mem_zipIdx_iff_getElem?,
    Bool.and_eq_true,decide_eq_true_eq]

theorem task (ok : AllPosts.Judgment bytes p t ids fid table)
    (slot : i ∈ ids) (idx : p.fns[i]? = some f) (has : f.body = some code) :
    f.requires = [] ∧ f.ensures = [] := by
  have live := ok.1
  obtain ⟨_,_,_,_,_,_,_,_,roots,_⟩ := Established.package live
  have checkedRoots := (Specifications.Demands.Typed.Roots.inspected roots).1
  have demands := (Specifications.Demands.Typed.inspected checkedRoots).1
  have bounds := (Specifications.Demands.inspected demands).1
  have scan := (Specifications.inspected (Specifications.Bounds.inspected bounds).1).2
  have found := (Specifications.atBody scan idx has).2
  have guarded := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp found).1).1
  simpa [slot] using guarded

def All (bytes : List UInt8) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (table : Table) (m : Goal.Meaning) :=
  ∀ (i : Nat) f code, p.fns[i]? = some f → f.body = some code →
    (∃ row, (i,row) ∈ t.functions ∧ EchoProgram.picked p f = some row ∧
      AllPosts.Public p t (Discharged.publicBody (i,row))) ∧
    ((i ∈ ids ∧ f.requires = [] ∧ f.ensures = []) ∨
      ((f,i) ∈ ordinary p ids ∧ ∀ args, Static.Admissible p f args → Goal.Within p f args →
        @Decision m bytes p table i f args))

theorem packageOfJudgment (ok : AllPosts.Judgment bytes p t ids fid table) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.entry = some fid ∧ generate p = some t ∧ Goal.Carriers.Live.Complete p t ∧
    Uniform.Boundary p table ∧
    ∃ m, Transports p table m ∧ All bytes p t ids table m := by
  have live := ok.1
  obtain ⟨read,same,root,packet,_,proofs,_⟩ := AllPosts.Judgment.package ok
  obtain ⟨model,rules⟩ := transport live
  refine ⟨read,same,root,packet,proofs,(entry live).1,model,rules,?_⟩
  intro j g block idx has
  have present := Option.isSome_iff_exists.mpr ⟨_,has⟩
  refine ⟨AllPosts.stream live idx present,?_⟩
  by_cases slot : j ∈ ids
  · exact .inl ⟨slot,task ok slot idx has⟩
  exact .inr ⟨member.mpr ⟨idx,present,slot⟩,fun _ good short =>
    decision ok rules slot idx has good short⟩

theorem package (ok : AllPosts.verify bytes = some (p,t,ids,fid,table)) :
    Raw.decodeAll bytes = some p ∧ (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    p.entry = some fid ∧ generate p = some t ∧ Goal.Carriers.Live.Complete p t ∧
    Uniform.Boundary p table ∧
    ∃ m, Transports p table m ∧ All bytes p t ids table m :=
  packageOfJudgment (AllPosts.judgment ok)

#print axioms member
#print axioms task
#print axioms packageOfJudgment
#print axioms package
end Makoto.S1.HostReserve.Projected.OrdinaryBodies
