import HostMixedPollingSend

/-! The constructor and polling loop leave every later launch
    and refusal slot blank, including the option target at 35. -/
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

variable {v w child : Mutex.Start} {status : Int} {base : Mutex.Machine}
open Listener.Configured (frame time)
open Worker.Joint.Single (cells)

def Blank (s : Store) := ∀ i, 31 ≤ i → i ≤ 43 → s.locals[i]? = some empty

theorem Blank.write {val : Raw.Full.Value} (h : Blank s) (lo : i ≤ 30) :
    Blank (EchoReceive.put s i val) := by
  intro j lower upper
  exact (putOther (by omega : i ≠ j)).trans (h j lower upper)

theorem Blank.header (h : Blank s) (cap : Nat) : Blank (seeded s cap) := by
  unfold seeded tagged assignedSlot
  split
  · exact (((h.write (by decide : 18 ≤ 30)).write (by decide : 19 ≤ 30)).write
      (by decide : 21 ≤ 30)).write (by decide : 22 ≤ 30)
  exact ((((h.write (by decide : 18 ≤ 30)).write (by decide : 20 ≤ 30)).write
      (by decide : 19 ≤ 30)).write (by decide : 21 ≤ 30)).write (by decide : 22 ≤ 30)

theorem Blank.result (h : Blank s) (cap : Nat) (status : Int) :
    Blank (signed (checked s cap) status) := by
  have keep : Blank (selected s cap) := by
    unfold selected
    split
    · exact h.write (by decide : 23 ≤ 30)
    exact (h.write (by decide : 23 ≤ 30)).write (by decide : 25 ≤ 30)
  exact ((((keep.write (by decide : 24 ≤ 30)).write (by decide : 26 ≤ 30)).write
    (by decide : 27 ≤ 30)).write (by decide : 28 ≤ 30))

theorem Blank.update (h : Blank s) : Blank (counted s) :=
  ((h.write (by decide : 29 ≤ 30)).write (by decide : 30 ≤ 30)).write (by decide : 22 ≤ 30)

theorem blankStart (h : Context p req r x q addr cap) (source : Layout p r.parent (code r x q) z)
    (filled : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some j)
    (size : 43 < r.parent.locals.length) :
    Blank (store (parentAt (node req r x q addr y) j (code r x q))) := by
  have time : (position r x q y).ticks < req.budget.steps := by
    obtain ⟨_,_,called,_⟩ := (Constructor.prepared mk).source
    exact called.room
  have which := (FirstWrap.Renew.slot h (Both.options source.counter) filled time mk).1
  obtain ⟨move,_⟩ := Decision.moved h filled
  have read := (Constructor.prepared mk).read
  rw [which] at read
  have eq : j.rest = EchoReceive.put (payload r x addr y) 7 empty :=
    (Prod.mk.inj (Option.some.inj (read.symm.trans move))).2
  change Blank j.rest
  intro i lo hi
  rw [eq]
  simp [payload,Decision.tested,stored,got,Limit.pair,Limit.result,Limit.port,Limit.before,
    Reader.receive,Reader.put,EchoReceive.put,Reader.prepared h.first.shape.ready,fresh,
    show i < r.parent.locals.length by omega,
    show 7 ≠ i by omega,show 6 ≠ i by omega,show 5 ≠ i by omega,show 4 ≠ i by omega,
    show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega]

#print axioms Blank.write
#print axioms Blank.header
#print axioms Blank.result
#print axioms Blank.update
#print axioms blankStart
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
