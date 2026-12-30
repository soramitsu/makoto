import HostMixedCapacityChoice

/-! Copy the waiter and seed the accepted count. The resulting
    store meets the ordinary loop invariant for the original socket
    and limit, including the still available accept destination. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

variable {fd : Int} {xs : List Nat}

def tagged (s : Store) (cap : Nat) :=
  EchoReceive.put (assignedSlot s cap) 21 (number (waiter cap) .U64)

def seeded (s : Store) (cap : Nat) :=
  EchoReceive.put (tagged s cap) 22 (number 0 .U64)

theorem typedSeed (live : Local p f s fd cap) (source : Layout p f body z) :
    Local p f (tagged s cap) fd cap ∧ Local p f (seeded s cap) fd cap := by
  have fit : Raw.Full.fits p true 64 (.Int .U64) (number (waiter cap) .U64) = true := by
    unfold waiter
    split <;> rfl
  have tag : Local p f (tagged s cap) fd cap :=
    (assignedOK live source).1.write (by decide : 18 ≤ 21) (by decide)
      source.waiterType fit (EchoReceive.numberFree ..)
  exact ⟨tag,tag.write (by decide : 18 ≤ 22) (by decide)
    source.countType rfl (EchoReceive.numberFree ..)⟩

theorem seededOK (live : Local p f s fd cap) (source : Layout p f body z) :
    let t := seeded s cap
    EchoParent.Poll t fd cap (waiter cap) 0 ∧
      t.locals[18]? = some (bit (decide (cap = 0))) ∧
      t.locals[19]? = some (number (waiter cap) .U64) ∧
      t.locals[20]? = (if cap = 0 then s.locals[20]? else some (number 1 .U64)) := by
  intro t
  obtain ⟨first,valid⟩ := typedSeed live source
  obtain ⟨prior,slot,flag,id⟩ := assignedOK live source
  have tag : (tagged s cap).locals[21]? = some (number (waiter cap) .U64) :=
    prior.toClean.atSlot (by decide) _
  have kept (i : Nat) (lt : i ≤ 20) : t.locals[i]? = (assignedSlot s cap).locals[i]? :=
    (putOther (by omega : 22 ≠ i)).trans (putOther (by omega : 21 ≠ i))
  exact ⟨⟨valid.toClean,valid.positive,valid.signed,valid.limit,valid.listener,
      (putOther (by decide : 22 ≠ 21)).trans tag,first.toClean.atSlot (by decide) _,
      by decide,valid.avail⟩,(kept 18 (by decide)).trans flag,(kept 19 (by decide)).trans slot,
    (kept 20 (by decide)).trans id⟩

theorem seed (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (paid : n+cost cap+2 ≤ b.steps) :
    steps b p f (30::31::xs) (joined a body n cap) =
      steps b p f xs (Mutex.movedTo a (OptionStep.frame body 21 (n+cost cap+2))
        (seeded (store a) cap)) := by
  obtain ⟨tag,valid⟩ := typedSeed live source
  obtain ⟨prior,slot,_⟩ := assignedOK live source
  obtain ⟨_,first⟩ := source.waiter
  obtain ⟨_,second⟩ := source.count
  have eval : Raw.Full.compute (tagged (store a) cap) EchoParent.zero =
      .ok (number 0 .U64,tagged (store a) cap) := by cbv
  refine (bind (tail := []) (xs := 31::xs) base tag first
    (by omega : n+cost cap < b.steps) (EchoParent.useStep base.caller prior.toClean
      (by decide) slot (numberLive ..))).trans ?_
  exact bind (tail := []) base valid second (by omega : n+cost cap+1 < b.steps)
    (EchoParent.bindStep base.caller tag.toClean (by decide) eval (numberLive ..))

#print axioms typedSeed
#print axioms seededOK
#print axioms seed
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
