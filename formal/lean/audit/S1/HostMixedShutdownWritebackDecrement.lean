import HostMixedShutdownWritebackRun

/-! The subtraction and assignment execute on the returned array.
    Only the acknowledged frame is removed from the remaining count. -/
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

def ending (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 18)

theorem decrementWithWrites (source : Nested.After.Source inner start leave)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (types : writeTypes p = true) (entry : EchoWriteback.Entry s xs n k k acc)
    (counted : EchoWriteback.Counted s t xs n k k acc)
    (ready : alignedService p g worker (returned saved body inner j)
      (data h (EchoWriteback.finish t ys) w) = true)
    (paid : Credit p worker (returned saved body inner j) view) :
    ∃ out, Writes t out ∧ EchoWriteback.Done s out ys n k acc ∧
      Passage p g worker (returned saved body inner j) (data h (EchoWriteback.finish t ys) w)
        (ending saved body inner (j+2)) (data h out w) ∧
      alignedService p g worker (ending saved body inner (j+2)) (data h out w) = true ∧
      Credit p worker (ending saved body inner (j+2)) view := by
  obtain ⟨_,sub⟩ := Nested.After.fetched (i := 7) (site := 45)
    (k := .Let 32 EchoWriteback.subtraction) source rfl
  obtain ⟨_,set⟩ := Nested.After.fetched (i := 8) (site := 46)
    (k := .Assign ⟨5,[]⟩ (.Copy 32)) source rfl
  obtain ⟨hs,array,same⟩ := EchoWriteback.finished counted.toSlots ys
  have used := (same 5 (by decide)).trans counted.used
  have frame := (same 23 (by decide)).trans counted.frame
  have bound := entry.bound
  have inside := entry.inside
  simp only [writeTypes,who.fn,Option.any_some,Bool.and_eq_true] at types
  let mid := put (EchoWriteback.finish t ys) 32 (number (n-k : Nat) .Usize)
  let out := put mid 5 (number (n-k : Nat) .Usize)
  have hm : Slots mid := hs.put _ (EchoReceive.numberFree ..)
  have at32 : mid.locals[32]? = some (number (n-k : Nat) .Usize) := atSlot hs (by decide) _
  have fit : fits p true 64 (.Int .Usize) (number (n-k : Nat) .Usize) = true :=
    Static.hasFits (by rfl) (.number (EchoReceive.extent (by omega)))
  have tm : typed p g mid = true := localWrite (activeType who ready) types.2 fit
  have td : typed p g out = true := localWrite tm (declarations who).2 fit
  obtain ⟨computed,more⟩ := paid.regular sub (by decide) ready
    (EchoReceive.ordinary who rfl (EchoWriteback.decrease g hs used frame inside (by omega))) rfl
  obtain ⟨written,left⟩ := more.regular set (by decide) (during (z := w) who ready tm)
    (EchoWriteback.assignStep who hm (by decide : 5 ≤ 32) access.count
      (EchoReceive.copy at32 (EchoReceive.numberLive ..) (EchoReceive.numberFree ..))
      (EchoReceive.numberLive ..)) rfl
  have keep (i : Nat) (lt : i < 32) (ne : i ≠ 5) : out.locals[i]? =
      (EchoWriteback.finish t ys).locals[i]? :=
    (putOther (Ne.symm ne)).trans (putOther (by omega : 32 ≠ i))
  have edits : Writes t out :=
    .set (.set (.set (.set .keep (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨out,edits,⟨hm.put _ (EchoReceive.numberFree ..),
    (keep 4 (by decide) (by decide)).trans array,atSlot hm (by decide) _,
    (keep 17 (by decide) (by decide)).trans ((same 17 (by decide)).trans counted.total),
    ?_,by omega,by omega,?_⟩,computed.chain written,during who ready td,left⟩
  · have stop := counted.stopped
    rw [decide_eq_false (Nat.lt_irrefl k)] at stop
    exact (keep 18 (by decide) (by decide)).trans ((same 18 (by decide)).trans stop)
  intro i lt ne4 ne5
  exact (keep i (by omega) ne5).trans ((same i ne4).trans (counted.before i lt))

theorem decrement (source : Nested.After.Source inner start leave)
    (who : EchoReceive.Caller p g h) (access : EchoWriteback.Access g)
    (types : writeTypes p = true) (entry : EchoWriteback.Entry s xs n k k acc)
    (counted : EchoWriteback.Counted s t xs n k k acc)
    (ready : alignedService p g worker (returned saved body inner j)
      (data h (EchoWriteback.finish t ys) w) = true)
    (paid : Credit p worker (returned saved body inner j) view) :
    ∃ out, EchoWriteback.Done s out ys n k acc ∧
      Passage p g worker (returned saved body inner j) (data h (EchoWriteback.finish t ys) w)
        (ending saved body inner (j+2)) (data h out w) ∧
      alignedService p g worker (ending saved body inner (j+2)) (data h out w) = true ∧
      Credit p worker (ending saved body inner (j+2)) view := by
  obtain ⟨out,_,result⟩ := decrementWithWrites source who access types entry counted ready paid
  exact ⟨out,result⟩

#print axioms decrementWithWrites
#print axioms decrement
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
