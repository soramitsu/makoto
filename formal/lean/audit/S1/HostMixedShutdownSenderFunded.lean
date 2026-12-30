import HostMixedShutdownSenderCredit

/-! Reduce the sender's clock to data progress at its own loop
    guards. The result includes exact receipt data and the original
    service sample stack, with the elapsed ticks accounted for. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
variable {bs : List UInt8}

theorem restored (obs : Samples p g worker (entered (context saved body inner j h t) code)
      (sending h sender t conn xs k w) (suspended view))
    (paid : Credit p worker (entered (context saved body inner j h t) code) (suspended view))
    (trail : Trail p g worker (entered (context saved body inner j h t) code)
      (sending h sender t conn xs k w) (returned saved body inner n) u) :
    Credit p worker (returned saved body inner n) view := by
  obtain ⟨r,past,after⟩ := obs.remaining trail .begin paid
  let origin : Caller := ⟨Raw.eraseFrame machine (Complete.pending body inner 9),
    saved.map (Raw.eraseFrame machine),view⟩
  have kept := past.caller (origin := origin) ⟨[],[],rfl,rfl,rfl⟩ (by change 7 ≠ 5;decide)
  rcases kept with ⟨frames,_,same,_,_⟩|⟨_,eq⟩
  · change origin.below = frames ++ origin.frame :: origin.below at same
    have lengths := congrArg List.length same
    simp only [List.length_append,List.length_cons] at lengths
    omega
  rw [eq] at after
  exact after

theorem funded [Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : check p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (positive : 0 < k) (inside : k ≤ n)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true)
    (paid : Credit p worker (cursor saved body inner j) view)
    (progress : ∀ code, sender.body = some code →
      Samples p g worker (entered (context saved body inner j h t) code)
        (sending h sender t conn xs k w) (suspended view)) :
    ∃ z sent record tick, Receipt p sender h conn xs n k acc t w z sent record ∧
      j+1 < tick ∧ tick ≤ worker.steps ∧
      Passage p g worker (cursor saved body inner j) (data h t w)
        (returned saved body inner tick) (data h (EchoFrameCall.restored t record sent) z) ∧
      Credit p worker (returned saved body inner tick) view := by
  obtain ⟨_,_,code,fn,_⟩ := source same verified checked point.call.access.sendFn
  obtain ⟨time,credit⟩ := paid.call point fn room ready
  have obs : Samples p g worker (entered (context saved body inner j h t) code)
      (sending h sender t conn xs k w) (suspended view) := progress code fn
  obtain ⟨other,z,sent,record,bodyAt,receipt,d,u,path,trail,bound,out⟩ :=
    replay same verified checked point who room input choice positive inside ready time
  cases Option.some.inj (fn.symm.trans bodyAt)
  rcases out with ⟨spent,actor,_⟩|⟨eq,time',dataAt⟩
  · rw [obs.room credit d u trail actor] at spent
    contradiction
  rw [eq,dataAt] at path trail
  exact ⟨z,sent,record,d.ticks,receipt,time',bound,path,restored obs credit trail⟩

#print axioms restored
#print axioms funded
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
