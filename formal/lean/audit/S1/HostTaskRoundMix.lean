import HostTaskRoundAppend

/-! Interleave whole parent rounds with individual scheduler
    selections of workers. The relation permits any supported real
    worker reply. It tracks the parent history at every prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

abbrev History := Schedule
inductive Event where
  | parent (yes : Bool) (misses : Nat)
  | worker (id : Nat)
  deriving Repr, DecidableEq

def account (ds : History) : List Event → History
  | [] => ds
  | .parent yes missed :: es => account (ds ++ [(yes,missed)]) es
  | .worker _ :: es => account ds es

inductive Mixed (m : Mutex.Machine) : Mutex.Table → History → List Event → Mutex.Table → Prop where
  | stop {r : Mutex.Table} {ds : History} : Mixed m r ds [] r
  | parent {r t u : Mutex.Table} {ds : History} {yes : Bool} {misses : Nat} {es : List Event}
      (step : Issued m r t (ending ⟨0,0,0⟩ ds) yes misses)
      (tail : Mixed m t (ds ++ [(yes,misses)]) es u) :
      Mixed m r ds (.parent yes misses :: es) u
  | worker {r t u : Mutex.Table} {ds : History} {i : Nat} {es : List Event}
      (step : WorkerMove m r t i) (tail : Mixed m t ds es u) :
      Mixed m r ds (.worker i :: es) u

variable {ds : History} {es xs ys : List Event}

theorem Mixed.run (path : Mixed m r ds es t) :
    Tasks.Reachable m (.running r) (.running t) := by
  induction path with
  | stop => exact .refl
  | parent head _ ih => exact Growth.append head.steps ih
  | worker head _ ih => exact Growth.append (.step .refl head.step) ih

theorem Mixed.preserved (path : Mixed m r ds es t) (initial : Inventory r ds) :
    Inventory t (account ds es) := by
  induction path with
  | stop => exact initial
  | parent head _ ih => exact ih (head.extended initial)
  | worker head _ ih => exact ih (head.preserves initial)

theorem Mixed.split (path : Mixed m r ds (xs ++ ys) t) :
    ∃ mid, Mixed m r ds xs mid ∧ Mixed m mid (account ds xs) ys t := by
  induction xs generalizing r ds with
  | nil => exact ⟨r,.stop,path⟩
  | cons x xs ih =>
    cases x with
    | parent yes missed =>
      cases path with
      | parent head tail =>
        obtain ⟨mid,a,b⟩ := ih tail
        exact ⟨mid,.parent head a,b⟩
    | worker i =>
      cases path with
      | worker head tail =>
        obtain ⟨mid,a,b⟩ := ih tail
        exact ⟨mid,.worker head a,b⟩

theorem Mixed.active (path : Mixed m r ds (xs ++ .worker i :: ys) t)
    (initial : Inventory r ds) :
    ∃ mid next q, Tasks.Reachable m (.running r) (.running mid) ∧
      WorkerMove m mid next i ∧ mid.tasks.read i = some (.live 14 q) ∧
      2 ≤ i ∧ i < 2 + grants (account ds xs) ∧ WorkerRow next i 14 := by
  obtain ⟨mid,start,tail⟩ := path.split
  cases tail with
  | worker head _ =>
    obtain ⟨low,high,⟨q,live⟩,row⟩ := head.selected (start.preserved initial)
    exact ⟨mid,_,q,start.run,head,live,low,high,row⟩


#print axioms Mixed.run
#print axioms Mixed.preserved
#print axioms Mixed.split
#print axioms Mixed.active
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
