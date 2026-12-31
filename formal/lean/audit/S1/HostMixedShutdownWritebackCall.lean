import HostMixedShutdownWritebackContext

/-! Enter the checked shift at the actual paid worker instruction.
    The next cursor keeps the suspended worker and its caller,
    and the child sees the original world and remaining tape. -/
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

theorem call (source : Nested.After.Source inner start leave)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (ok : check p = true) (target : EchoWriteback.Target p f)
    (fn : f.body = some code) (counted : EchoWriteback.Counted s t xs n k k acc)
    (ready : alignedService p g worker (shiftAt saved body inner j) (data h t w) = true)
    (paid : Credit p worker (shiftAt saved body inner j) view) :
    let x := context saved body inner j h t xs.length w
    Passage p g worker (shiftAt saved body inner j) (data h t w)
      (entered x code) (localData x f xs k n) ∧
      Credit p worker (entered x code) (suspended view) := by
  obtain ⟨_,op⟩ := Nested.After.fetched (i := 6) (site := 44) (k := EchoWriteback.shiftKind)
    source rfl
  have active := Continuous.active (Bool.and_eq_true_iff.mp ready).1
  have length : saved.length = h.saved.length := active.sync.1
  have depth : h.room + h.saved.length + 1 = worker.depth := active.sync.2.1
  have time : j < worker.steps := paid.inTime op
  obtain ⟨ordinary,sig⟩ := accepted ok target.found
  have loan := EchoWriteback.borrow target counted.toSlots counted.array counted.used counted.frame
  intro x
  refine paid.expense (a := {}) ?_ ?_ ready ?_ ?_ ?_
  · simp [spent,shiftAt,machine,EchoStart.cursor,Scan.waiting,Raw.advance,op,time]
  · simp only [shiftAt,EchoStart.cursor,Scan.waiting,Raw.Full.place,machine,Raw.advance,op]
    exact (by decide : 44 < (47 : Nat))
  · simp only [shiftAt,EchoStart.cursor,Scan.waiting,effectAt,machine,Raw.advance,op,Option.map_some]
    exact EchoWriteback.openStep who room target ordinary sig loan w.world w.tape
  · simp only [shiftAt,EchoStart.cursor,Scan.waiting,Raw.step,Raw.dispatch,machine,
      Raw.advance,op,Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,ite_false,
      Raw.plan,EchoWriteback.shiftKind,Raw.invoke,target.found,fn,Raw.act,
      show ¬ j + 1 > worker.steps by omega,show ¬ saved.length + 1 ≥ worker.depth by omega]
    exact ⟨trivial,rfl⟩
  · simp only [shiftAt,EchoStart.cursor,Scan.waiting,erase,machine,Raw.eraseFrame,List.map_cons,
      Raw.eraseCont,Raw.EchoBudget.Guards.atPC op,Watch.check,Bool.and_false,Bool.false_eq_true,
      ite_false,Raw.plan,EchoWriteback.shiftKind,Raw.invoke,target.found,fn]
    rfl

#print axioms call
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
