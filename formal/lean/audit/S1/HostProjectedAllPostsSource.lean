import HostProjectedFieldsPackage
import DataCarrierJudgment

/-! Recover execution evidence and the original obligation stream
    from the checked source and semantic validity of the complete packet.
    Neither proof search nor a printed transcript is required. -/
namespace Makoto.S1.HostReserve.Projected.AllPosts
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes observer : List UInt8} {r : Coverage.Transcript.Route}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair

theorem automatic (ok : Established bytes p t ids fid table) :
    Generated.Automatic.check bytes 2 108 = some (p,t,ids) := by
  have code := (programIff.mp ok.1).1
  have main := (framedIff.mp code).1
  exact (Passage.Frontier.ListenerSteps.Balance.WindowsPair.inspected.mp (executableIff.mp main).1).1

theorem outside (ok : Established bytes p t ids fid table) :
    Typed.Mixed.Outside (@Typed.MixedReplay) bytes p ids :=
  Typed.Mixed.generated Typed.realizes (automatic ok) (Established.coreRows ok).2

def Public (p : Schema.Program) (t : Packet) (gs : List Goal.Obligation) :=
  (∀ g ∈ gs, Ukehi.Claim.obligation g ∈ Discharged.published t ∧
    Supplied p g.binders ∧ ∀ m, Goal.Follows p m → Goal.Carriers.Valid m p g) ∧
  ∀ m, Goal.Follows p m → @Duty.Valid m p gs

theorem stream (ok : Established bytes p t ids fid table)
    (idx : p.fns[i]? = some f) (body : f.body.isSome = true) :
    ∃ row, (i,row) ∈ t.functions ∧ EchoProgram.picked p f = some row ∧
      Public p t (Discharged.publicBody (i,row)) := by
  obtain ⟨_,_,⟨m,law⟩,route,_⟩ := Generated.Automatic.source (automatic ok)
  have ordered := route.mp (Established.coreRows ok).2 m law
  obtain ⟨row,mem,pick,_⟩ := ordered.atBody idx body
  have includeRow : ∀ g ∈ Discharged.publicBody (i,row),
      Ukehi.Claim.obligation g ∈ Discharged.published t := by
    intro g own
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(i,row),mem,List.mem_map.mpr ⟨g,own,rfl⟩⟩))
  refine ⟨row,mem,pick,?_,?_⟩
  · intro g own
    have found := includeRow g own
    exact ⟨found,Established.inhabited ok (List.mem_append_left _ found)⟩
  intro model follows g own
  exact (Established.coreRows ok).2 model follows _ (includeRow g own)

#print axioms automatic
#print axioms outside
#print axioms stream
end Makoto.S1.HostReserve.Projected.AllPosts
