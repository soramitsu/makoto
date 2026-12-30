import HostMixedShutdownPassageBalanceTable

/-! The shared counter stores a residue. At shutdown the
    checked total fits in U64. The accounting equation then
    rules out wraparound and gives a live worker on every
    short read, without relying on a pre-existing wake. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

theorem Account.short (h : Account m j.pool total) (fits : total < 2^64)
    (cell : j.pool.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩)
    (lt : x < (total : Int)) : HasWorker j := by
  obtain ⟨due,count,workers,counter,eq⟩ := h
  have same := Option.some.inj (counter.value.symm.trans cell)
  have small : (count : Int) < (2:Int)^64 := by omega
  simp only [Rounds.residue,Int.emod_eq_of_lt (Int.natCast_nonneg _) small,
    EchoCounter.word,number] at same
  have value : (count : Int) = x := by simpa using same
  obtain ⟨i,mem⟩ := List.exists_mem_of_length_pos (show 0 < due.length by omega)
  obtain ⟨low,w,live⟩ := workers.owns _ mem
  exact ⟨_,low,_,_,live⟩

theorem Account.sends (h : Account m j.pool total) (paid : Signal.Paid p worker j.pool xs) :
    Sends m j := by
  intro _ _ _ i lo tag w live
  cases (paid.rows.active live).2.2.2 (by omega)
  obtain ⟨_,_,workers,_⟩ := h
  exact (workers.active _ lo _ live).notRet

theorem Account.counted (h : Account m j.pool total)
    (watch : Drain.Watch p f body sp fd cap total j i) : Counted p j := by
  intro _ _ _ _ _ actual v live ready x cell lt
  obtain ⟨_,_,slot,_,phase⟩ := watch
  cases Option.some.inj (slot.symm.trans live)
  have value : (store v).locals[22]? = some (number total .U64) := by
    cases phase with
    | poll a | test a | park a | exit a => exact a.data.count
  have same := Option.some.inj (value.symm.trans ready.data.count)
  have eq : total = actual := by simp [number] at same; omega
  subst actual
  exact .inl (h.short ready.bounds.2.2 cell lt)

#print axioms Account.short
#print axioms Account.sends
#print axioms Account.counted
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
