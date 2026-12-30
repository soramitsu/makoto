import HostMixedShutdownWritebackGuard

/-! Resume with the exact retained suffix. The old and new stores
    account for the whole received extent. On a nonzero remainder,
    the caller has fresh credit at the next range check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {xs ys : List Int} {h : Calls.State} {w : IOState emptyObs}
    {code : Raw.Block} {start leave : Span}
open EchoWriteback (Entry Slots atSlot)
open EchoReceive (put putOther)
variable {conn : Int}

theorem complete [Meaning] (shifts : EchoTyped.Shifts p) (ok : check p = true)
    (flow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true)
    (types : writeTypes p = true) (locals : Scan.types p = true)
    (source : Nested.After.Source inner start leave)
    (write : EchoWriteback.Site p g f start leave) (who : EchoReceive.Caller p g h)
    (room : 0 < h.room) (buf : EchoBuffer.Ready xs n)
    (entry : EchoWriteback.Entry s xs n k k acc) (counted : EchoWriteback.Counted s t xs n k k acc)
    (socket : s.locals[0]? = some (number conn .I64)) (positive : 0 < k)
    (ready : alignedService p g worker (shiftAt saved body inner j) (data h t w) = true)
    (paid : Credit p worker (shiftAt saved body inner j) view)
    (prior : view.here.head? = some (.seen (.drain n))) :
    ∃ ys out tick, EchoBuffer.Shift p h.input xs n k ys ∧
      EchoWriteback.Moved p f h.live h.input t xs ys n k ∧
      EchoWriteback.Done s out ys n k acc ∧ EchoFrameCall.Start out conn ys (n-k) (acc+k) ∧
      n-k < n ∧ j+5 < tick ∧ tick ≤ worker.steps ∧
      let d := resume saved body inner tick (n-k)
      let m := data h (EchoFrameCall.headState out (n-k)) w
      Passage p g worker (shiftAt saved body inner j) (data h t w) d m ∧
      alignedService p g worker d m = true ∧ Credit p worker d (sampleAfter view (n-k)) := by
  obtain ⟨ys,j',shifted,move,after,_,path,fit,credit⟩ :=
    runShift shifts ok flow source write who room buf entry counted ready paid
  obtain ⟨out,done,writeback,typed,left⟩ :=
    decrement source who write.access types entry counted fit credit
  have smaller : n-k < n := by have := entry.inside; omega
  obtain ⟨last,shape,rest⟩ := again source who locals done.toSlots done.used typed left prior smaller
  have bound : j'+4 ≤ worker.steps := by
    have within := clockBound rest
    unfold resume at within
    split at within <;> exact within
  exact ⟨ys,out,j'+4,shifted,move,done,⟨done.toSlots,
    (done.before 0 (by decide) (by decide) (by decide)).trans socket,
    done.array,done.used,done.counter,done.running,move.ready,done.checked⟩,
    smaller,by omega,bound,path.chain (writeback.chain last),shape,rest⟩

#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
