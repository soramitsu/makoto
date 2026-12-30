import HostMixedPollingLiveCount

/-! The accepted count is a U64 in the actual typed frame.
    At the ceiling it stays fixed. Otherwise the addition fits. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {v w child : Mutex.Start} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

variable {total : Nat} {rights : S1.Frame}

namespace Count

def room (s : Store) (total : Nat) :=
  EchoReceive.put s 29 (bit (decide (total < EchoCounter.ceiling)))

def bumped (s : Store) (total : Nat) :=
  EchoReceive.put (room s total) 30 (number (EchoCounter.increment total) .U64)

def counted (s : Store) (total : Nat) :=
  EchoReceive.put (bumped s total) 22 (number (EchoCounter.increment total) .U64)

theorem signedCount (live : Count p f s fd cap total) (ops : Tail f l hi lo) :
    Raw.Data.inRange .U64 (total : Int) = true := by
  have decl := ops.count
  simp only [field,Option.any_eq_true,decide_eq_true_eq] at decl
  obtain ⟨d,slot,ty⟩ := decl
  have shape := live.shape
  simp only [typed,Bool.and_eq_true,Static.zipAll] at shape
  have fit := shape.2 22 _ d live.count slot
  rw [ty] at fit
  simpa only [number,Raw.Full.fits,decide_true,Bool.true_and] using fit

theorem bound (live : Count p f s fd cap total) (ops : Tail f l hi lo) :
    Raw.Data.inRange .U64 (EchoCounter.increment total) = true := by
  unfold EchoCounter.increment
  split
  · rw [Raw.Full.rangeEq]
    change 0 ≤ ((total+1 : Nat) : Int) ∧ ((total+1 : Nat) : Int) < 2^64
    unfold EchoCounter.ceiling at *
    omega
  exact live.signedCount ops

theorem less (live : Count p f s fd cap total) (ops : Tail f l hi lo) :
    Raw.Full.compute s compareLimit = .ok (bit (decide (total < EchoCounter.ceiling)),s) := by
  have literal : Raw.Full.constant (.Int "18446744073709551615" .U64) =
      some (number 18446744073709551615 .U64) := by
    rw [Raw.Full.constant,ops.parsed]
    rfl
  have c : readOperand s (.Const (.Int "18446744073709551615" .U64)) =
      some (number 18446744073709551615 .U64,s) := by rw [readOperand,literal]; rfl
  have val : Raw.Full.binary .Lt (number total .U64) (number 18446744073709551615 .U64) =
      .ok (bit (decide (total < EchoCounter.ceiling))) := by
    change Except.ok (bit (decide ((total : Int) < (EchoCounter.ceiling : Int)))) = _
    simp
  rw [compareLimit,Raw.Full.compute,EchoReceive.copy live.count (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,Bind.bind,Except.bind,c,val]
  rfl

theorem addition {a b c : Int} (ar : Raw.Full.arith false 64 .Add a b = .ok c) :
    Raw.Full.binary .Add (number a .U64) (number b .U64) = .ok (number c .U64) := by
  change (do return number (← Raw.Full.arith false 64 .Add a b) .U64 : X Raw.Full.Value) = _
  rw [ar]
  rfl

theorem bump {x y z : Int} (slot : s.locals[22]? = some (number x .U64))
    (c : readOperand s (.Const (.Int "1" .U64)) = some (number y .U64,s))
    (eq : x+y = z) (fit : Raw.Full.Fits false 64 z) :
    Raw.Full.compute s increment = .ok (number z .U64,s) := by
  have ar : Raw.Full.arith false 64 .Add x y = .ok z := by
    rw [Raw.Full.arith,Raw.Full.exact,eq,if_pos fit]
  have val := addition ar
  rw [increment,Raw.Full.compute,EchoReceive.copy slot (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,Bind.bind,Except.bind,c,val]
  rfl

theorem more (live : Count p f s fd cap total) (ops : Tail f l hi lo)
    (enough : total < EchoCounter.ceiling) :
    Raw.Full.compute s increment = .ok (number (EchoCounter.increment total) .U64,s) := by
  have fit : Raw.Full.Fits false 64 (EchoCounter.increment total) := (Raw.Full.rangeEq ..).mp (live.bound ops)
  have eq : (total : Int)+1 = EchoCounter.increment total := by
    rw [EchoCounter.increment,if_pos enough]
    omega
  have read : readOperand s (.Const (.Int "1" .U64)) = some (number 1 .U64,s) := by cbv
  exact bump live.count read eq fit

#print axioms signedCount
#print axioms bound
#print axioms less
#print axioms addition
#print axioms bump
#print axioms more
end Count
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
