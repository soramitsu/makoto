import HostMixedShutdownPassageSilent

/-! Count potential failed accepts by indexing the original tape.
    This avoids nested tail functions when the horizon is large. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

variable {rs : Machine.Tape emptyObs}

def sweep (fd : Int) (rs : Machine.Tape emptyObs) : Nat → Nat → Nat → Nat
  | 0,_,bad => bad
  | n+1,i,bad =>
    let status := (rs i (EchoParent.acceptSite fd)).val.status
    sweep fd rs n (i+1) (bad + if status < 0 then 1 else 0)

def fast (fd : Int) (cap n total : Nat) (rs : Machine.Tape emptyObs) :=
  decide (0 < cap ∧ cap ≤ EchoCounter.ceiling ∧
    cap + sweep fd rs (2*n) 0 0 ≤ total+n)

theorem sweepExact (fd : Int) (rs : Machine.Tape emptyObs) (n i bad : Nat) :
    sweep fd rs n i bad = bad + failures fd n (fun k => rs (k+i)) := by
  induction n generalizing i bad with
  | zero => rfl
  | succ n ih =>
    have shift : Machine.tail (fun k => rs (k+i)) = (fun k => rs (k+(i+1))) := by
      funext k
      exact congrArg rs (show k+1+i = k+(i+1) by omega)
    rw [sweep,ih,failures,shift,Nat.add_assoc]
    simp only [EchoParent.status,Nat.zero_add]

theorem fastExact (fd : Int) (cap n total : Nat) (rs : Machine.Tape emptyObs) :
    fast fd cap n total rs = sufficient fd cap n total rs := by
  simp only [fast,sufficient,sweepExact,Nat.zero_add,Nat.add_zero]

theorem fastEnough (ok : fast fd cap n total rs = true) : enough fd cap n total rs = true :=
  enoughOfCount ((fastExact fd cap n total rs).symm.trans ok)

#print axioms sweepExact
#print axioms fastExact
#print axioms fastEnough
end Passage
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
