import HostTaskRoundIssuer
import HostTaskRoundLockRelease

/-! The worker with its own budget has the same launch and
    ownership rules as the original driver. Both rules apply starting
    immediately after the first mutex is allocated. -/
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

theorem serviceBirth : BirthAction p q ((service p a worker).dispatch q) := by
  simp only [service]
  split
  · split <;> trivial
  exact cycleBirth

theorem serviceHolds (held : OwnsMutex q) : Holds ((service p a worker).dispatch q) := by
  simp only [service]
  split
  · split
    · rename_i ok
      exact heldCall (provisioned ok).2
    trivial
  exact held.cycle

theorem scheduledPool : PoolOps p (scheduled p a worker) := by
  constructor
  · intro node
    simp only [scheduled,machine,driver,fallback,workerTail,Echo.choices,Growth.connected]
    split
    · trivial
    split
    · trivial
    split
    · exact choiceBirth
    split
    · exact choiceBirth
    split
    · trivial
    exact serviceBirth
  · intro node held
    simp only [scheduled,machine,driver,fallback,workerTail,Echo.choices,Growth.connected]
    split
    · exact held.made (by assumption)
    split
    · exact held.wrapped (by assumption)
    split
    · exact held.choose
    split
    · exact held.choose
    split
    · rename_i u hit
      obtain ⟨id,h⟩ := held
      exact ⟨id,by rw [admissionSlot hit,h]⟩
    exact serviceHolds held

theorem firstRoster (q : Mutex.Start) : Carrying (freshPool q) := by
  have empty : ∀ j, 2 ≤ j → (freshPool q).tasks.read j = none := by
    intro j low
    simp [freshPool,Tasks.Table.push,Tasks.Table.put,Tasks.Table.empty,show j ≠ 1 by omega]
  refine ⟨⟨Nat.le_refl _,rfl,⟨q,rfl⟩,?_,empty⟩,?_⟩
  · intro j low high
    exact False.elim (Nat.not_lt_of_ge low high)
  · intro i w low live
    rw [empty i low] at live
    contradiction

theorem launchPool (ok : launch p a worker = some r) : Carrying r := by
  obtain ⟨_,q,_,_,_,opening,steps⟩ := launched ok
  have fid : a.fid = 10 := by
    simp only [launch,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at ok
    exact ok.choose_spec.1
  rw [fid] at steps
  obtain ⟨_,log⟩ := logExists (r := freshPool q) steps
  exact log.carryingOf scheduledPool (firstRoster q)


#print axioms serviceBirth
#print axioms serviceHolds
#print axioms scheduledPool
#print axioms firstRoster
#print axioms launchPool
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
