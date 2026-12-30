import HostWorkerSharedLeave

/-! From decoded bytes to both returns on a nonpositive first
    read. Scheduling and wake delivery stay separate from the local
    continuation. The counter's value is supplied only at firing. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (perform runs matchesAdvice Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {obs : Machine.Obs}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}

variable {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

variable {loc : Nat → Span} {counter : EchoCounter.Site → Stmt} {t : Store}

variable {old : Int}

structure Completion (p : Schema.Program) (body : EchoStart.Body) (b : Raw.Budget)
    (x y : Int) (q w : Start) (t : Store) : Prop where
  received : receive p b q = some (true,closing w body x t)
  requested : WorkerTurn.finishAt b p (closing w body x t) =
    some (.atomic 2 3 (EchoCounter.op .service (resume w body x t)))
  fire : ∀ (m : Mutex.Machine) (r : Table) (i : Nat) (old : Int) (out : Choices.State),
    m.wrap 3 = AtomicWords.add → r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word old⟩ →
      (Tasks.Fire m r i 14 (.atomic 2 3 (EchoCounter.op .service (resume w body x t))) out ↔
        out = .running ((r.resume i 14 (resumed w body x t old)).replaceCell 2
          (some ⟨.atomic,3,EchoCounter.word ((old+1) % (2:Int)^64)⟩)))
  finish : ∀ old, Raw.Data.inRange .U64 old = true →
    ∃ last : Raw.Frame Raw.Window, last.fid = 14 ∧
      leave p b (resumed w body x t old) =
        some (⟨last,[],27+(decide (y ≠ 0)).toNat⟩,notify (decide (y ≠ 0)),fun _ => none)

theorem completes [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (waiter : y = 0 ∨ y = 1)
    (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps)
    (no : (z.data.host.tape 0 (request x)).val.status ≤ 0) :
    ∃ t, Completion p body b x y q w t := by
  have miss : ¬ 0 < (reply w x).status := by rw [h.requested]; omega
  obtain ⟨t,run⟩ := h.ran
  rw [if_neg miss] at run
  obtain ⟨ran,_,_,live,asked⟩ := run
  exact ⟨t,ran,asked,fun _ _ _ _ _ wrap found => atomic wrap found,
    fun _ range => leaves h.transferred worker sites live accepted waiter range room⟩

theorem completionFromBytes [Meaning] {bs : List UInt8} (ok : inspect bs = some p) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body, ∀ (b : Raw.Budget) (z : Start) (x y : Int),
      1 < b.depth → 0 < x → Raw.Data.inRange .I64 x = true → (y = 0 ∨ y = 1) →
      27 + (decide (y ≠ 0)).toNat ≤ b.steps →
        ∃ q w, Prefix p f g decl body b x y z q w ∧
          ((z.data.host.tape 0 (request x)).val.status ≤ 0 →
            ∃ t, Completion p body b x y q w t) := by
  obtain ⟨unique,f,decl,g,_,_,body,_,_,_,_,_,entry,point,sites,accepted⟩ := inspected ok
  refine ⟨unique,f,decl,g,body,?_⟩
  intro b z x y depth pos signed waiter room
  obtain ⟨q,w,ran⟩ := first entry point sites accepted pos signed waiter z (by omega) depth
  exact ⟨q,w,ran,completes ran point.worker sites accepted waiter room⟩

#print axioms completes
#print axioms completionFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
