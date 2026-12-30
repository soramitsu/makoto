import HostWorkerSharedBoth
import HostWorkerSharedStopped

/-! From the worker declarations, establish the type of the first
    nonpositive receive and both possible scheduled returns. -/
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

variable {bs : List UInt8}

theorem completing [Meaning] (h : Prefix p f g decl body b x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (accepted : EchoClose.accepts p = true) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < b.depth) (room : 27 + (decide (y ≠ 0)).toNat ≤ b.steps)
    (no : (z.data.host.tape 0 (request x)).val.status ≤ 0) :
    ∃ t, Completion p body b x y q w t ∧
      ∀ old, Raw.Data.inRange .U64 old = true →
        Retirement p b (resumed w body x t old) y := by
  apply both h worker sites accepted waiter depth room no
  intro t received
  exact typedAtBreak h.transferred worker tested pos waiter (by omega)
    (by rw [h.requested]; exact no) received

theorem retirementFromBytes [Meaning] (ok : inspect bs = some p) (tested : statusTypes p = true) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    ∃ f decl g body, ∀ (b : Raw.Budget) (z : Start) (x y : Int),
      1 < b.depth → 0 < x → Raw.Data.inRange .I64 x = true → (y = 0 ∨ y = 1) →
      27 + (decide (y ≠ 0)).toNat ≤ b.steps →
        ∃ q w, Prefix p f g decl body b x y z q w ∧
          ((z.data.host.tape 0 (request x)).val.status ≤ 0 →
            ∃ t, Completion p body b x y q w t ∧
              ∀ old, Raw.Data.inRange .U64 old = true →
                Retirement p b (resumed w body x t old) y) := by
  obtain ⟨unique,f,decl,g,_,_,body,_,_,_,_,_,entry,point,sites,accepted⟩ := inspected ok
  refine ⟨unique,f,decl,g,body,?_⟩
  intro b z x y depth pos signed waiter room
  obtain ⟨q,w,ran⟩ := first entry point sites accepted pos signed waiter z (by omega) depth
  exact ⟨q,w,ran,completing ran point.worker sites accepted tested pos waiter depth room⟩

#print axioms completing
#print axioms retirementFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
