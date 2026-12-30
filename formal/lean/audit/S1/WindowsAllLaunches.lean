import WindowsRetryLaunch
import WindowsServiceSource

/-! Link the original Core bytes and the public statement packet to
    every launch class supported by the Windows source decision.
    Termination is only claimed under the appropriate conditions. -/
namespace Makoto.S1.WindowsSource.Launch.Program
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

open Execution

open ValidatorBridge.Flow.Joins.Standalone (scan Audit)
variable {a : Audit}

def Result (bs : Bytes) (p : Schema.Program) (t : Packet) (ids : List Nat) (fid : Nat)
    (r : WindowsMeaning.Table) :=
  FullResult bs p t ids fid r ∧ Begins bs p ids fid r ∧ Finished bs p ids fid ∧
    Retry.All bs p ids fid ∧ EchoLaunch.Safe bs p ids fid

theorem sound (read : validate bs = some (p,t,ids,fid,r,a))
    (readyNow : ready p ids fid = true) (partialOK : Retry.covers bs p ids fid = true)
    (goals : Generated.AllGoals p t) : Result bs p t ids fid r := by
  have all := soundness read goals
  obtain ⟨_,_,idx,_⟩ := all.2.2
  obtain ⟨_,start,finish⟩ := tested all readyNow
  exact ⟨all,start,finish,Retry.retry all.1.1 idx partialOK,
    EchoLaunch.generated (validated.mp read).1 goals⟩

def check (bs : Bytes) := do
  let (p,t,ids,fid,r,a) ← Launch.check bs
  guard (Retry.covers bs p ids fid)
  return (p,t,ids,fid,r,a)

theorem checked : check bs = some (p,t,ids,fid,r,a) ↔
    Launch.check bs = some (p,t,ids,fid,r,a) ∧ Retry.covers bs p ids fid = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,_,_,read,_,ok,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,ok⟩
  rintro ⟨read,ok⟩
  exact ⟨_,_,_,_,_,_,read,(),ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem verified (ok : check bs = some (p,t,ids,fid,r,a)) :
    validate bs = some (p,t,ids,fid,r,a) ∧ Generated.AllGoals p t ∧ Result bs p t ids fid r := by
  obtain ⟨launch,retries⟩ := checked.mp ok
  obtain ⟨read,goals,_⟩ := launched launch
  exact ⟨read,goals,sound read (Launch.checked.mp launch).2.2 retries goals⟩

theorem paired (archive : WindowsSource.qualify bs xf xs yf ys prelude =
    some (p,t,ids,x,y,fid,r))
    (pass : scan bs 256 64 ids fid = some a)
    (readyNow : ready p ids fid = true) (partialOK : Retry.covers bs p ids fid = true) :
    Result bs p t ids fid r ∧ ∀ i, (i < xs.length ∨ i < ys.length) ↔
      ∃ g, (published t)[i]? = some g ∧ WindowsSource.Joint p x y xs ys i g := by
  obtain ⟨_,_,_,_,read,goals,_⟩ := pairedCorrect archive
  exact ⟨sound (validated.mpr ⟨read,pass⟩) readyNow partialOK goals,atWitness archive⟩

#print axioms sound
#print axioms checked
#print axioms verified
#print axioms paired
end Makoto.S1.WindowsSource.Launch.Program
