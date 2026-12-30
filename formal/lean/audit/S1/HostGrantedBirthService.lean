import HostGrantedBirthListener
import HostGrantedListenerReturns

/-! Extract the ordinary service checks from the same paired release.
    Check the remaining frame and cap facts on the decoded setup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated


variable {xf yf prelude : Bytes} {xs ys : List Bytes} {n : Nat} {x y : Ofuda.Files.Ledger}


open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint

theorem supportedListener
    (ok : WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
      some (p,packet,[10],x,y,10)) :
    Transcript.echo bs = some p ∧ 19 ≤ slice ∧ Observation.accepts p = true ∧
    Publication.checked p Raw.EchoBudget.worker slice = true := by
  obtain ⟨goal,_,_,_⟩ := WindowsPair.releaseIff.mp ok
  have pair := (WindowsPair.readScheduled (WindowsPair.readBound
    (WindowsPair.readGoals goal).1).1).1
  obtain ⟨input,gate,_⟩ := WindowsPair.inspected.mp (WindowsPair.fromPair pair).1
  simp only [WindowsPair.passes,List.isEmpty_cons,Bool.false_or,
    Bool.and_eq_true,Option.isSome_iff_exists] at gate
  obtain ⟨_,p',active⟩ := gate
  have same := (Generated.Automatic.source input).1
  have core := (Transcript.checked (sameCore active).1).1
  cases (same p').mp ((Raw.uniqueAt core p').mpr rfl)
  obtain ⟨read,_,valid⟩ := sameCore active
  simp only [supports,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at valid
  obtain ⟨wide,tape,_,_,_,_,_,_,checked,_⟩ := valid
  exact ⟨read,wide,tape,checked⟩

def uncappedSetup (bs : List UInt8) (pick : Profiles.Policy) (minimum slice : Nat) := do
  let (p,s,t) ← startup bs pick minimum slice
  guard (ListenerFrames.check p && Handles.uncapped p (Observation.node emptyObs s.first.before))
  return (p,s,t)

theorem uncappedIff : uncappedSetup bs pick minimum slice = some (p,s,t) ↔
    startup bs pick minimum slice = some (p,s,t) ∧ ListenerFrames.check p = true ∧
    Handles.uncapped p (Observation.node emptyObs s.first.before) = true := by
  simp only [uncappedSetup,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Static.guarded,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,hit,_,both,rfl,rfl,rfl⟩
    exact ⟨hit,both⟩
  rintro ⟨hit,both⟩
  exact ⟨_,_,_,hit,(),both,rfl,rfl,rfl⟩

#print axioms supportedListener
#print axioms uncappedIff
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
