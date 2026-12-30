import HostGrantedStreamInfinite
import HostGrantedGeneralRelease

/-! The concrete driver retains progress when the caller budget
    expires. No restriction on starting cursor, observation or tape. -/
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
open Handles
variable {obs : Machine.Obs} {a : HostBox.Request obs} {v : Node obs}

local notation "issue" => WindowsPair.release bs xf xs yf ys prelude depth budget slice n =
  some (p,packet,[10],x,y,10)
local notation "original" => Metered.current p pick minimum slice Raw.EchoBudget.worker a
local notation "handed" => Tasks.initial 10 v

theorem progressAt (ok : issue) (id : a.fid = 10) (args : a.args = [])
    (depthOK : 0 < a.budget.depth) (hit : Dispatch.read bs a = .handoff v) :
    ∀ z, Tasks.Reachable original handed z → JobSafe original z := by
  obtain ⟨goal,_,_,_⟩ := WindowsPair.releaseIff.mp ok
  have pair := (WindowsPair.readScheduled (WindowsPair.readBound
    (WindowsPair.readGoals goal).1).1).1
  obtain ⟨read,goals⟩ := WindowsPair.fromPair pair
  have valid : Transcript.Certified bs p (drivers p pick minimum slice) :=
    (WindowsPair.correct read).2.2.2 goals pick minimum
  have progress := handoffProgress (a := Metered.inputOf a) (o := a.oracle)
    (tape := a.tape) (v := v) (supportedListener ok).1 valid ⟨id,args,depthOK⟩ hit
  change ∀ z, Tasks.Reachable original (Tasks.initial a.fid v) z → JobSafe original z at progress
  rw [id] at progress
  exact progress

theorem liveAt (ok : issue)
    (hit : Dispatch.read bs a = .handoff v)
    (ready : Metered.inspect p pick minimum slice a v = some r) :
    Tasks.Fair.Continues original handed := by
  obtain ⟨⟨id,args,deep,words,gate⟩,_⟩ := Metered.inspected.mp ready
  have safe := progressAt (pick := pick) (minimum := minimum) ok id args (by omega) hit
  have never := (Metered.released (pick := pick) (minimum := minimum)
    ok id args deep hit words gate).1
  refine ⟨fun _ path => (safe _ path).2 _ rfl,?_⟩
  intro z path
  cases z with
  | running => exact ⟨_,rfl⟩
  | exit => exact False.elim (never _ path)
  | fault => exact False.elim ((safe _ path).1 _ rfl)

#print axioms progressAt
#print axioms liveAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
