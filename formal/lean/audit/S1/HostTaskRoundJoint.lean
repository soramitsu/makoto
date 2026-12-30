import HostTaskRoundPoolOps

/-! One invariant for all running continuations of a configured
    driver. It tracks the real dispatch log, permits every interleaving
    and uses the original table at the start of each transition. -/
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

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

variable {xs : List (Nat × Mutex.Act)}

structure Joint (r : Mutex.Table) : Prop where
  jobs : Carrying r
  state : ∃ rx tx, Statistics r rx tx
  count : ∃ n, Counter r n

structure Setup (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) : Prop where
  cells : CellOps p worker m
  pool : PoolOps p m
  wrap : m.wrap 3 = AtomicWords.add

theorem provisionSetup : Setup p worker (scheduled p a worker) :=
  ⟨scheduledOps,scheduledPool,rfl⟩

theorem originalSetup : Setup p root.budget (fullDriver p a) :=
  ⟨original,originalPool,rfl⟩

theorem Log.additions (path : Log m r xs t) (rules : Setup p worker m)
    (start : Counter r n) : Counter t (n + tally xs) := by
  induction path with
  | start => exact start
  | record _ live fire ih =>
    rw [tally_append,← Nat.add_assoc]
    simp only [tally,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact counterFire (rules.cells _).2 rules.wrap fire ih

theorem Joint.tracked (start : Joint r) (rules : Setup p worker m)
    (path : Tasks.Reachable m (.running r) (.running t)) :
    Joint t ∧ Suffix p m r t ∧
      ∀ log, Log m r log t → ∀ n, Counter r n → Counter t (n + tally log) := by
  obtain ⟨xs,seen⟩ := logExists path
  obtain ⟨x,y,inv⟩ := start.state
  obtain ⟨n,cell⟩ := start.count
  obtain ⟨u,v,stats,_⟩ := seen.statistics rules.cells inv
  exact ⟨⟨seen.carryingOf rules.pool start.jobs,⟨u,v,stats⟩,
    ⟨_,seen.additions rules cell⟩⟩,seen.suffixOf rules.pool.birth start.jobs.toRoster,
    fun _ log _ old => log.additions rules old⟩

theorem Joint.onlyParent (h : Joint r) (rules : Setup p worker m)
    (live : r.tasks.read i = some (.live tag q))
    {c : Mutex.Start} {k : Option Nat → Mutex.Start}
    (grant : m.dispatch q = .spawn j c k) : i = 1 ∧ tag = 10 ∧ j = 14 ∧ Born p q c := by
  have parent : i = 1 := by
    apply Classical.byContradiction
    intro ne
    have held := h.jobs.workerOf rules.pool live ne
    rw [grant] at held
    contradiction
  have born := rules.pool.birth q
  rw [grant] at born
  exact ⟨parent,(h.jobs.active live).2.2.1 parent,born⟩


#print axioms provisionSetup
#print axioms originalSetup
#print axioms Log.additions
#print axioms Joint.tracked
#print axioms Joint.onlyParent
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
