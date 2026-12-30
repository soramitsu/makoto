import HostGrantedStreamHandoff
import HostGrantedRefusalComplete
import TaskFairSchedule

/-! Every finite running prefix after both grants admits a weakly
    fair continuation. Each of its cuts carries the shared account. -/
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


open HostReserve.VC.Package.Echo.Parent (inputsAt)

theorem allSafe
    (ok : qualify bs xf xs yf ys prelude depth budget slice n pick minimum =
      some (p,packet,x,y,s,r)) (o : Heap.Oracle) :
    let m := system p pick minimum slice o
    let start := Tasks.initial 10 s.first.before
    ∀ z, Tasks.Reachable m start z → JobSafe m z := by
  have source := (supportedListener (qualifyIff.mp ok).1).1
  obtain ⟨valid,hit⟩ := (allOracles ok o).1
  have awake : root.fid = 10 ∧ root.args = [] ∧ 0 < root.budget.depth := ⟨rfl,rfl,by decide⟩
  exact handoffProgress (a := root) (tape := inputsAt 1) (o := o) source valid awake hit

theorem continues
    (ok : qualify bs xf xs yf ys prelude depth budget slice n pick minimum =
      some (p,packet,x,y,s,r)) (both : Both o) :
    Tasks.Fair.Continues (system p pick minimum slice o) (Tasks.initial 10 s.first.before) := by
  have safe := allSafe ok o
  refine ⟨fun _ path => (safe _ path).2 _ rfl,?_⟩
  intro z path
  cases z with
  | running t => exact ⟨_,rfl⟩
  | exit v => exact False.elim ((allOracles ok o).2.2.1.mp ⟨_,path⟩ both)
  | fault why => exact False.elim ((safe _ path).1 why rfl)

theorem infinite
    (ok : qualify bs xf xs yf ys prelude depth budget slice n pick minimum =
      some (p,packet,x,y,s,r)) (both : Both o)
    (prefixPath : Tasks.Reachable (system p pick minimum slice o)
      (Tasks.initial 10 s.first.before) (.running t)) :
    let m := system p pick minimum slice o
    ∃ states choose, Tasks.Fair.Schedule m t states choose ∧
      Tasks.Fair.WeaklyFair m states choose ∧
      ∀ k, BalanceAt m o s.first.before (states k) := by
  obtain ⟨states,choose,path,fair⟩ := (continues ok both).schedule prefixPath
  exact ⟨_,_,path,fair,fun k => (allOracles ok o).2.1 _ (path.reached prefixPath k)⟩

#print axioms allSafe
#print axioms continues
#print axioms infinite
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
