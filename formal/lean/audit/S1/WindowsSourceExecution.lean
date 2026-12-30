import WindowsSourcePositions
import ValidatorBridgeStandaloneReuse
import ValidatorBridgeStandaloneDrive
import HostProjectedCursorPackage

/-! The standalone scan works on the same bytes as the obligations.
    Every entry accepted by its checked call table has a protected
    prefix for every host trace. The service branch is explicit. -/
namespace Makoto.S1.WindowsSource.Execution
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

open Generated CoreVC.Native
variable {xf yf prelude : Bytes} {xs ys : List Bytes} {x y : Ofuda.Files.Ledger}

open ValidatorBridge.Flow.Joins.Standalone
open ValidatorBridge.Flow.Joins
open HostReserve.Projected.OrdinaryBodies
variable {a : Audit}

def Prepared (bs : Bytes) (p : Schema.Program) (fid : Nat) (a : Audit) :=
  a.program = p ∧ p.entry = some fid ∧
  ((a.omitted = [] ∧ Direct a fid) ∨
    (a.omitted = [7,10,14] ∧ fid = 10 ∧ Service bs p)) ∧
  Interprocedural.Closed p a.scope ∧ a.ids.Nodup ∧
  (∀ i ∈ a.ids, ∃ f, p.fns[i]? = some f ∧ f.body.isSome = true ∧ Interprocedural.Safe p i f a.scope) ∧
  ∀ i args b start, a.beginAt i args b = some start →
    i ∉ a.omitted ∧ Calls.Begins p i args b start.fn start.control start.store ∧
    (∀ input, SafeAt p start.fn b start.control (Calls.boot start.fn i start.store b input) a.scope) ∧
    (args.flatMap Raw.Full.Value.owners).Nodup ∧ Raw.Full.typed p start.fn start.store = true ∧
    ∀ input, Runs p start.fn b start.control (Calls.boot start.fn i start.store b input) a.scope

theorem checked (read : translate bs = some (p,t,ids,fid,r))
    (goals : AllGoals p t) (ok : scan bs 256 64 ids fid = some a) :
    Prepared bs p fid a := by
  obtain ⟨same,pass,control,choice⟩ := reuse (obligations read goals).1.1 ok
  subst p
  obtain ⟨_,_,_,nd,_,closed,_,safe⟩ := ValidatorBridge.Flow.Joins.Standalone.source pass
  refine ⟨rfl,(controlChecked pass control).1,choice,closed,nd,safe,?_⟩
  intro i args b start prepare
  obtain ⟨_,included,begins,safeAt⟩ := through pass prepare
  exact ⟨included,begins,safeAt,attempts pass prepare⟩

def FullResult (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat)
    (fid : Nat) (r : WindowsMeaning.Table) :=
  Correct bs p ∧ OrdinaryBodies.Dual.Correct bs p t ids r ∧ ∃ a, Prepared bs p fid a

theorem full (read : translate bs = some (p,t,ids,fid,r))
    (ok : scan bs 256 64 ids fid = some a) :
    Generated.AllGoals p t → FullResult bs p t ids fid r := by
  intro laws
  have claims := (sameGoals (translation.mp read).1).mp laws
  have accepted := (obligations read claims).1
  exact ⟨sound read claims,(Dual.package accepted).2.2.2.2,a,checked read claims ok⟩

#print axioms checked
#print axioms full
end Makoto.S1.WindowsSource.Execution
