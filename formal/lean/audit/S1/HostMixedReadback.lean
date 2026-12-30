import HostMixedSingle

/-! A live wrapper is observable in the resulting task. The next
    allocation index advances and negating the answer changes the
    value stored in the actual destination slot. A single generous
    check at the current tick covers every entry allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {k : Nat} {o : Heap.Oracle} {s : HostBox.Memory obs}
  {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {a : HostBox.Request emptyObs} {r t : Mutex.Table}
    {m : Mutex.Machine} {q v : Mutex.Start} {w : Wrap} {worker : Raw.Budget}
    {minimum slice : Nat} {u : Heap.Oracle} {z y : PoolState emptyObs}

def queryAt (p : Schema.Program) (a : HostBox.Request emptyObs) (q : Mutex.Start) :=
  wrapper p (recap a (q.ctrl.ticks + 1)).budget q

theorem queried (hit : wrapper p (recap a n).budget q = some w) :
    queryAt p a q = some w := by
  obtain ⟨_,_,_,_,call,_⟩ := (verified hit).call
  have paid : q.ctrl.ticks < (recap a (q.ctrl.ticks + 1)).budget.steps :=
    Nat.lt_succ_self _
  exact (Clock.sameWrapper call.room paid rfl p w a.oracle).1.trans hit

theorem storedAnswer (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start)
    (w : Wrap) (o : Heap.Oracle) :
    (Constructor.result p b q w o).aux w.site.dst =
      some (.optional (if o q.data.next then some (SharedCells.wrapped w.cell) else none)) := by
  simp [Constructor.result,published,setSlot]

theorem oppositeResult (p : Schema.Program) (b : Raw.Budget) (q : Mutex.Start)
    (w : Wrap) (o : Heap.Oracle) :
    flipped p b o q w ≠ Constructor.result p b q w o := by
  intro same
  have eq := congrArg (fun z : Mutex.Start => z.aux w.site.dst) same
  dsimp only [flipped] at eq
  rw [storedAnswer,storedAnswer] at eq
  cases bit : o q.data.next <;> simp [bit] at eq

theorem changed (hit : wrapper p b q = some w) (m : Mutex.Machine) (o : Heap.Oracle) :
    (machine p b (fun j => !o j) m).dispatch q ≠ (machine p b o m).dispatch q := by
  rw [again hit,again hit]
  exact fun same => oppositeResult p b q w o (Tasks.Action.next.inj same)

theorem price (pos : 0 < slice) (hit : queryAt p a q = some w) (minimum : Nat)
    (worker : Raw.Budget) :
    let m := Clock.renew p a minimum slice worker
    ∃ v, m.dispatch q = .next v ∧ v.data.next = q.data.next + 1 := by
  dsimp only
  let b := (recap a (q.ctrl.ticks+1)).budget
  have use : wrapper p b q = some w := hit
  have act := again use a.oracle (Clock.renew p a minimum slice worker)
  rw [Clock.activeDispatch pos (q.ctrl.ticks+1) minimum p a worker q] at act
  exact ⟨_,act,rfl⟩

#print axioms queried
#print axioms storedAnswer
#print axioms oppositeResult
#print axioms changed
#print axioms price
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers
