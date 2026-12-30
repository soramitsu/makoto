import HostWorkerSharedFinish

/-! Follow each ordinary write in the first receive. The receive-site
    check already tests the buffer and status declarations. Also
    inspect the two temporaries for copying and testing the status. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open EchoReceive (localType)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y old : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}

def statusTypes (p : Schema.Program) : Bool :=
  p.fns[7]?.any fun g => localType g 12 (.Int .I64) && localType g 13 .Bool

theorem localWrite {i : Nat} {ty : Schema.Ty} {v : Raw.Full.Value}
    (shape : typed p g t = true) (slot : localType g i ty = true)
    (fit : fits p true 64 ty v = true) : typed p g (EchoReceive.put t i v) = true := by
  simp only [localType,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at slot
  obtain ⟨d,idx,_,kind⟩ := slot
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll] at shape ⊢
  refine ⟨by simpa [EchoReceive.put] using shape.1,fun j w e found loc => ?_⟩
  by_cases h : i = j
  · subst j
    rw [idx] at loc
    cases loc
    have lt := (List.getElem?_eq_some_iff.mp idx).choose
    rw [← shape.1] at lt
    simp [EchoReceive.put,lt] at found
    subst w
    rw [kind]
    exact fit
  exact shape.2 j w e (by simpa [EchoReceive.put,h] using found) loc

def testedInput (x y : Int) := EchoStart.tested (EchoStart.initialized x y) 0 0

theorem inputTypes (worker : EchoStart.Worker p g body sp)
    (signed : Raw.Data.inRange .I64 x = true) (waiter : y = 0 ∨ y = 1) :
    typed p g (EchoReceive.space (testedInput x y) 0) = true := by
  have decl := worker.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,sock⟩,buf⟩,used⟩,size⟩,_⟩,_⟩,_⟩,_⟩ := decl
  have range : Raw.Data.inRange .U64 y = true := by rcases waiter with rfl|rfl <;> decide
  have init := EchoStart.initialType (p := p) g worker.width sock worker.parent signed range
  have arr := encodeArray p (EchoStart.bytes 4096)
  rw [show (EchoStart.bytes 4096).length = 4096 by exact List.length_replicate] at arr
  have fill := localWrite init buf (Static.hasFits (by rfl) (Static.widen arr))
  have count := localWrite (v := number 0 .Usize) fill used
    (Static.hasFits (by rfl) (.number (by decide)))
  have rounds := localWrite (v := number 0 .U64) count worker.round
    (Static.hasFits (by rfl) (.number (by decide)))
  have gate := localWrite (v := bit true) rounds worker.condition (Static.hasFits (by rfl) .bit)
  have inc := localWrite (v := number 1 .U64) gate worker.increment
    (Static.hasFits (by rfl) (.number (by decide)))
  have step := localWrite (v := number 1 .U64) inc worker.round
    (Static.hasFits (by rfl) (.number (by decide)))
  have endAt := localWrite (v := bit false) step worker.atEnd (Static.hasFits (by rfl) .bit)
  exact localWrite (v := number 4096 .Usize) endAt size
    (Static.hasFits (by rfl) (.number (by decide)))

theorem statusStore {out : Host.State} {s : Store} {bs : Host.Bytes}
    (worker : EchoStart.Worker p g body sp) (tested : statusTypes p = true)
    (ht : typed p g (EchoReceive.space s 0) = true) (size : bs.length = 4096)
    (done : Written (EchoReceive.space s 0) 11 (some 4) bs out t) :
    typed p g (EchoReceive.put (EchoReceive.put t 12 (number out.status .I64)) 13
      (bit (decide (out.status ≤ 0)))) = true := by
  have decl := worker.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨_,buf⟩,_⟩,_⟩,_⟩,dst⟩,_⟩,_⟩ := decl
  simp only [statusTypes,worker.receive.worker,Option.any_some,Bool.and_eq_true] at tested
  have written : typed p g t = true := by
    apply done.typed ht
    · intro d slot
      simp only [resultSlot,slot,Bool.and_eq_true,decide_eq_true_eq] at dst
      exact dst.1.1.2
    intro j d eq slot
    cases eq
    simp only [localType,slot,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at buf
    exact .inr (by rw [buf.2,size])
  have copied := localWrite (v := number out.status .I64) written tested.1
    (Static.hasFits (by rfl) (Static.widen (done.statusHas p)))
  exact localWrite copied tested.2 (Static.hasFits (by rfl) .bit)

#print axioms localWrite
#print axioms inputTypes
#print axioms statusStore
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
