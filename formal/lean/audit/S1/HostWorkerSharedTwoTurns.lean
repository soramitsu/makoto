import HostWorkerSharedScheduled

/-! Close the gap between the first receive and actual task steps.
    Once the issued worker is selected twice in succession, the
    atomic count changes once and the worker alone is retired. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}

open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {bs : List UInt8} {m : Mutex.Machine} {i level minimum slice : Nat} {r : Table}

def TwoTurns (m : Mutex.Machine) (k : Start) :=
  ∀ r : Table, ∀ i old, i ≠ 1 → r.tasks.read i = some (.live 14 k) →
    Raw.Data.inRange .U64 old = true → m.wrap 3 = AtomicWords.add →
    r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word old⟩ →
    ∃ u last, Tasks.Step m (.running r) (.running u) ∧
      Tasks.Step m (.running u) (.running last) ∧
      last.tasks.read i = some (.done 14 Raw.Full.unit) ∧
      (∀ j, j ≠ i → last.tasks.read j = r.tasks.read j) ∧
      last.cells.read 2 = some ⟨.atomic,3,EchoCounter.word ((old+1) % (2:Int)^64)⟩ ∧
      ∀ j, j ≠ 2 → last.cells.read j = r.cells.read j

theorem twoTurns [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (depth : 1 < b.depth)
    (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps)
    (no : (z.data.host.tape 0 (request x)).val.status ≤ 0) :
    ∃ t, Completion p body b x y q w t ∧
      ∀ m, ListenerRules p b m → ∀ level minimum slice,
        TwoTurns (Interrupt.driver p level minimum slice b m) (closing w body x t) := by
  obtain ⟨t,closed,returns⟩ :=
    completing h worker sites accepted tested pos waiter depth room no
  refine ⟨t,closed,?_⟩
  intro m law level minimum slice r i old child live valid wrap found
  have result := closed.afterFire (level := level) (minimum := minimum) (slice := slice)
    (returns old valid) law waiter child wrap found
  have selected := (dispatched (level := level) (minimum := minimum) (slice := slice)
    h worker sites accepted tested pos waiter depth (by omega)
    (by rw [h.requested];exact no) closed.received law).2
  refine ⟨_,_,.schedule live ?_,result.2⟩
  rw [selected]
  exact (result.1 _).mpr rfl

theorem twoFromBytes [Meaning] (ok : inspect bs = some p) (tested : statusTypes p = true) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body, ∀ (b : Raw.Budget) (z : Start) (x y : Int),
      1 < b.depth → 0 < x → Raw.Data.inRange .I64 x = true → (y = 0 ∨ y = 1) →
      27 + (decide (y ≠ 0)).toNat ≤ b.steps →
        ∃ q w, Prefix p f g decl body b x y z q w ∧
          ((z.data.host.tape 0 (request x)).val.status ≤ 0 →
            ∃ t, Completion p body b x y q w t ∧
              ∀ m, ListenerRules p b m → ∀ level minimum slice,
                TwoTurns (Interrupt.driver p level minimum slice b m) (closing w body x t)) := by
  obtain ⟨unique,f,decl,g,_,_,body,_,_,_,_,_,entry,point,sites,accepted⟩ := inspected ok
  refine ⟨unique,f,decl,g,body,?_⟩
  intro b z x y depth pos signed waiter room
  obtain ⟨q,w,ran⟩ := first entry point sites accepted pos signed waiter z (by omega) depth
  exact ⟨q,w,ran,twoTurns ran point.worker sites accepted tested pos waiter depth room⟩

#print axioms twoTurns
#print axioms twoFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
