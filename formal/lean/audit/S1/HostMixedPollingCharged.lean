import HostMixedPollingSchedule

/-! Account for workers running between the refusal and the failed
    launch increment. Use the actual cell at each possible firing,
    retaining every other worker, its state and the lock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

def CounterAt (s : Mutex.Table) (y : Int) :=
  s.cells.read 2 = some ⟨.atomic,3,EchoCounter.word y⟩ ∧ Raw.Data.inRange .U64 y = true

def Charged (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap total : Nat) (m : Mutex.Machine) (v : Mutex.Start)
    (d : Again.Increment) (s : Mutex.Table) (y : Int) :=
  ∃ w, m.dispatch (d.resume 42 (EchoCounter.word y)) = .next w ∧
    w.ctrl.ticks = v.ctrl.ticks+13 ∧ Ready p f body l fd cap total w ∧
    let r := (FirstPair.raised s d y).resume 1 10 w
    r.tasks.read 1 = some (.live 10 w) ∧ r.tasks.next = s.tasks.next ∧
    (∀ j, j ≠ 1 → r.tasks.read j = s.tasks.read j) ∧ r.cells.read 1 = s.cells.read 1 ∧
    r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word (EchoCounter.update .failed y)⟩ ∧
    Offset.Alone.Safe m (.running r)

theorem PendingCharge.fired (pending : PendingCharge p f body l fd cap total m v a d)
    (bound : 1 < s.tasks.next) (add : m.wrap 3 = AtomicWords.add)
    {y : Int} (cell : CounterAt s y) :
    (∀ z, Tasks.Fire m s 1 10 (.atomic 2 3 (EchoCounter.op .failed d.resume)) z →
      Offset.Alone.Safe m z) ↔ Charged p f body l fd cap total m v d s y := by
  have kept := Again.afterIncrement (r := s) (d := d) (x := y) (i := 1) (t := 10)
  have late : 1 < (FirstPair.raised s d y).tasks.next := bound
  constructor
  · intro safe
    obtain ⟨w,turn,time,ready⟩ := pending.rejoin y cell.2
    have before := safe _ ((Again.incremented add cell.1).mpr rfl)
    refine ⟨w,turn,time,ready,rfl,rfl,?_,kept.2.2.1,kept.2.1,
      (FirstPair.consume kept.1 late turn).mp before⟩
    intro j ne
    change ((FirstPair.raised s d y).tasks.put 1 _).read j = _
    simp only [Tasks.Table.put,if_neg ne]
    exact kept.2.2.2 j ne
  rintro ⟨w,turn,_,_,_,_,_,_,_,safe⟩ z hit
  rw [(Again.incremented add cell.1).mp hit]
  exact (FirstPair.consume kept.1 late turn).mpr safe

theorem PendingCharge.scheduled (pending : PendingCharge p f body l fd cap total m v a d)
    (parent : t.tasks.read 1 = some (.live 10 a)) (bound : 1 < t.tasks.next)
    (add : m.wrap 3 = AtomicWords.add)
    (cells : ∀ s, Delay m t (.running s) → ∃ y, CounterAt s y) :
    Offset.Alone.Safe m (.running t) ↔ Delay.Clean m t ∧
      ∀ s, Delay m t (.running s) → ∀ y, CounterAt s y →
        Charged p f body l fd cap total m v d s y := by
  have enabled (s) (path : Delay m t (.running s)) :
      ∃ z, Tasks.Fire m s 1 10 (.atomic 2 3 (EchoCounter.op .failed d.resume)) z := by
    obtain ⟨_,cell⟩ := cells s path
    exact ⟨_,(Again.incremented add cell.1).mpr rfl⟩
  rw [Delay.enabled parent bound pending.charge enabled]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun path => ?_
  have kept := (path.live parent bound).2
  constructor
  · exact fun safe _ cell => (pending.fired kept add cell).mp safe
  intro outcomes
  obtain ⟨y,cell⟩ := cells s path
  exact (pending.fired kept add cell).mpr (outcomes y cell)

#print axioms PendingCharge.fired
#print axioms PendingCharge.scheduled
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
