import HostMixedShutdownWorkerRoundRange
import HostMixedShutdownWorkerRoundSessions
import HostMixedShutdownWindowsSource

/-! The policy, floor, slice and worker allowance can be selected
    separately at each active request and observation. A replay
    result holds for every admitted concrete choice sequence. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
variable {p : Schema.Program} {bs : List UInt8} {slice : Nat} {drivers : Drivers}

namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept Duration.SharedEntry
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi

def Serves (p : Schema.Program) (drivers : Drivers) :=
  ∀ a, Awake a → ∀ obs, ∃ b n policy floor,
    Raw.EchoBudget.fundedWorker p b = true ∧ 19 ≤ n ∧
    drivers obs a = relative (Observation.family (reference p policy floor n b)) obs a

theorem adaptive (run : serviceAt bs slice = some p) (extra : frameChecks bs p = true)
    (served : Serves p drivers) : Certified bs p drivers ∧ Schedule.Sessions bs p drivers := by
  obtain ⟨source,_,valid⟩ := sameCore run
  simp only [supports,Bool.and_eq_true,and_assoc] at valid
  obtain ⟨_,_,_,_,_,_,_,_,ok,_⟩ := valid
  have shallow := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have test := (Bool.and_eq_true_iff.mp (Decision.required (Shallow.facts shallow).1).2.2).1
  have first := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp test).1).1).1
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp first).1).2
  suffices cert : Certified bs p drivers from ⟨cert,Schedule.sessions source cert⟩
  apply Startup.sufficient source start
  intro meaning eqs f slot a awake obs tape o
  obtain ⟨b,n,policy,floor,paid,wide,same⟩ := served a awake obs
  have cert := budgetService run extra paid wide policy floor
  rw [same]
  exact Startup.requests (Transcript.checked source).2.2 (cert.2.2 meaning eqs).2
    f slot a awake obs tape o

namespace WindowsPair
variable {xf yf : Bytes} {xs ys : List Bytes} {depth budget : Nat}
    {t : Packet} {ids : List Nat} {left right : Ofuda.Header}

theorem byRequest (ok : inspect bs depth budget slice = some (p,t,ids)) (goals : Generated.AllGoals p t)
    (served : ids = [10] → Serves p drivers) :
    Certified bs p drivers ∧ (ids = [10] → Schedule.Sessions bs p drivers) := by
  obtain ⟨check,allowed,extra⟩ := inspected.mp ok
  simp only [passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists] at allowed
  rcases allowed with rfl|⟨rfl,other,run⟩
  · exact ⟨Generated.Automatic.correct check goals drivers,by simp⟩
  have decoded := (Coverage.Transcript.checked (sameCore run).1).1
  have eq := ((Generated.Automatic.source check).1 other).mp ((Raw.uniqueAt decoded other).mpr rfl)
  simp only [covers,List.isEmpty_cons,Bool.false_or] at extra
  obtain ⟨cert,replayed⟩ := adaptive (eq ▸ run) extra (served rfl)
  exact ⟨cert,fun _ => replayed⟩

theorem selections (ok : qualify bs xf xs yf ys depth budget slice = some (p,t,ids,left,right))
    (served : ids = [10] → Serves p drivers) :
    Certified bs p drivers ∧ (ids = [10] → Schedule.Sessions bs p drivers) := by
  obtain ⟨read,goals⟩ := fromPair ok
  exact byRequest read goals served

#print axioms selections
#print axioms byRequest
end WindowsPair
#print axioms adaptive
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
