import HostTypedClockPrefixEntry
import HostTypedClockWindows

/-! Lift the typed scheduler witnesses to all safety cases of the Windows
    pair. Constructor handoffs retain the original service contract. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Prefix
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {bs : List UInt8} {p : Schema.Program} {f : Func}
    {a : HostBox.Request obs} {rest : Driver obs} {allow : Bool}

def Resource (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) : Prop :=
  Limited bs p a ∧ ∃ site ticks, Dispatch.read bs a = .ordinary (.rejected .limit site ticks) ∧
    HostReserve.enter p a = .rejected .limit site ticks ∧
    HostReserve.entry bs a = .rejected .limit site ticks ∧ AtLimit p a site ticks

theorem resource (ok : Limited bs p a) : Resource bs p a := by
  obtain ⟨site,ticks,dispatch,bad,entry⟩ := ok.1
  exact ⟨ok,site,ticks,dispatch,bad,entry,limitIff.mp bad⟩

theorem safety [Meaning] (ok : Mixed.Decision (@Carried) bs p a f rest allow) :
    Returned bs p a f ∨ Mixed.Transferred bs p a f rest allow ∨
      (allow = true ∧ Resource bs p a) := by
  rcases ok with done | transfer | ⟨allowed,no⟩
  · exact .inl (finished done)
  · exact .inr (.inl transfer)
  · exact .inr (.inr ⟨allowed,resource (limited no)⟩)

#print axioms resource
#print axioms safety
end Makoto.S1.Cooperative.Network.Typed.Clock.Prefix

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
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}
    {m : Meaning} {i : Nat} {f : Func} {code : Raw.Block}
    {args : List Raw.Full.Value}

variable {obs : Machine.Obs} {a : HostBox.Request obs}

/-- For any qualified invocation, the dispatcher either delivers the
    contracted value, hands control to the service, or supplies a timed
    prefix witness at the exact reported resource boundary. -/
theorem clockDecision
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (eqs : Goal.Follows p m) (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f a.args) (pre : @Requires m p f a.args) :
    ∀ policy floor, @Typed.Clock.Returned obs m bs p a f ∨
      @Typed.Mixed.Transferred obs m bs p a f
        (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker))
          obs (Typed.Mixed.inputOf a)) true ∨
      Typed.Clock.Prefix.Resource bs p a := by
  intro policy floor
  letI : Meaning := m
  have certified := (clockRuns ok).2.2.2.2 policy floor
  have decision := certified.request eqs idx body good pre
  exact (Typed.Clock.Prefix.safety decision).imp_right (Or.imp_right And.right)

/-- Handoffs are excluded outside the service slot, including for
    every total function regardless of the available budget. -/
theorem clockSafety
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (eqs : Goal.Follows p m) (idx : p.fns[a.fid]? = some f) (body : f.body = some code)
    (direct : a.fid ≠ fid ∨ f.mayDiverge = false ∨ a.fid ∉ ids)
    (good : Static.Admissible p f a.args) (pre : @Requires m p f a.args) :
    @Typed.Clock.Returned obs m bs p a f ∨ Typed.Clock.Prefix.Resource bs p a := by
  have away : a.fid ∉ ids := by
    rcases direct with ne | total | away
    · exact mixedSlot ok idx (.inl ne)
    · exact mixedSlot ok idx (.inr total)
    · exact away
  have proof := (clockRuns ok).2.2.1
  exact ((proof.2.2 m eqs a.next a.fid away f code idx body a.args good pre a.input).1
    a.budget obs a.world a.fuel a.oracle a.tape).imp_right Typed.Clock.Prefix.resource

#print axioms clockDecision
#print axioms clockSafety
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
