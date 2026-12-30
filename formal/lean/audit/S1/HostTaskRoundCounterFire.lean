import HostTaskRoundCounterDriver

/-! Count at the actual firing, with the counter word fetched from
    the current pool. A fresh allocation cannot alias the counter.
    A lock on the atomic cell cannot fire. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {n : Nat} {act : Mutex.Act}

def residue (n : Nat) := EchoCounter.word ((n : Int) % (2:Int)^64)

structure Counter (r : Mutex.Table) (n : Nat) : Prop where
  fresh : 2 < r.cells.next
  value : r.cells.read 2 = some ⟨.atomic,3,residue n⟩

def addCount : Mutex.Act → Nat
  | .atomic .. => 1
  | _ => 0

def workerAdds (m : Mutex.Machine) (r : Mutex.Table) (i : Nat) : Nat :=
  match r.tasks.read i with
  | some (.live _ q) => addCount (m.dispatch q)
  | _ => 0

theorem addWord (n : Nat) :
    AtomicWords.add (residue n) (EchoCounter.word 1) = residue (n + 1) := by
  unfold residue EchoCounter.word
  rw [AtomicWords.arithmetic]
  change number (((n:Int) % (2:Int)^64 + 1) % (2:Int)^64) .U64 = _
  rw [Int.emod_add_emod,Int.natCast_add,Int.natCast_one]

theorem counterFire (ok : CounterOp act) (wrap : m.wrap 3 = AtomicWords.add)
    (hit : Tasks.Fire m r i tag act (.running t)) (start : Counter r n) :
    Counter t (n + addCount act) := by
  cases hit with
  | next | host | finish | spawnNo | spawnYes | join =>
    exact ⟨start.fresh,start.value⟩
  | intoInner => contradiction
  | newCell =>
    have free := start.fresh
    refine ⟨Nat.lt_succ_of_lt free,?_⟩
    simp [Tasks.Table.push,Tasks.Table.put,Nat.ne_of_lt free,start.value,addCount]
  | @withLock j ty call old oracle after result found ran =>
    have apart : 2 ≠ j := by
      intro eq
      subst j
      rw [start.value] at found
      cases found
    refine ⟨start.fresh,?_⟩
    simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.put,apart,start.value,addCount]
  | @atomic j ty op old found =>
    obtain ⟨rfl,rfl,k,rfl⟩ := ok
    rw [start.value] at found
    cases found
    refine ⟨start.fresh,?_⟩
    simp [Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Atomic.commit,wrap,addWord,addCount]

theorem counterStep (live : r.tasks.read i = some (.live tag q))
    (hit : Tasks.Fire (fullDriver p a) r i tag ((fullDriver p a).dispatch q) (.running t))
    (start : Counter r n) : Counter t (n + workerAdds (fullDriver p a) r i) := by
  simp only [workerAdds,live]
  exact counterFire dispatchCounter rfl hit start

theorem WorkerMove.counter (h : WorkerMove (fullDriver p a) r t i) (start : Counter r n) :
    Counter t (n + workerAdds (fullDriver p a) r i) := by
  obtain ⟨_,_,live,_,hit⟩ := h.active
  exact counterStep live hit start

#print axioms addWord
#print axioms counterFire
#print axioms counterStep
#print axioms WorkerMove.counter

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
