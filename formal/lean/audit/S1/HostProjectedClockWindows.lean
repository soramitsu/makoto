import HostProjectedClockDispatch
import HostTypedReleaseMain

/-! Pair both target receipts with the projected entry on their common Core.
    Preserve the service boundary for a main that reaches a dispatcher. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {ids : List Nat}
    {drivers : Coverage.Drivers} {fid : Nat}

def Covered (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (drivers : Coverage.Drivers) (fid : Nat) : Prop :=
  Clock.Package.Main bs p ids drivers fid ∧
  ∃ f, p.fns[fid]? = some f ∧
  ∀ b (obs : Machine.Obs) w fuel input next oracle (tape : Machine.Tape obs),
    let init : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,w,input⟩
    Aligned bs p ids (actual init oracle tape) f (drivers obs init)

theorem covered (noneAt : absent p = true) (proof : Clock.Package.Main bs p ids drivers fid) :
    Covered bs p ids drivers fid := by
  refine ⟨proof,?_⟩
  obtain ⟨correct,_,f,_,idx,_,_,_,all⟩ := proof
  refine ⟨f,idx,?_⟩
  intro b obs w fuel input next oracle tape
  exact aligned noneAt correct.1 idx ((all next input).1 b obs w fuel oracle tape).2.1

#print axioms covered
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

theorem releaseProjected
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (noneAt : Typed.Clock.Projection.absent p = true) :
    (ids = [] ∧ ∀ drivers, Typed.Clock.Projection.Covered bs p [] drivers fid) ∨
    (ids = [10] ∧ fid = 10 ∧ (∃ s, Typed.Detach.Opening p s) ∧
      ∀ policy floor, Typed.Clock.Projection.Covered bs p ids
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))) fid) := by
  rcases releaseMain ok with ⟨empty,all⟩ | ⟨only,start,opened,service⟩
  · exact .inl ⟨empty,fun d => Typed.Clock.Projection.covered noneAt (all d)⟩
  · exact .inr ⟨only,start,opened,fun policy floor =>
      Typed.Clock.Projection.covered noneAt (service policy floor)⟩

#print axioms releaseProjected
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
