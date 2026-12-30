import HostMixedCapacityLayout

/-! Recover the capacity, descriptor, frame and unused ordinary
    destinations from the constructor's actual moved store. Subsequent
    writes preserve the shared slots and do not change the limit. -/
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

variable {fd : Int}

structure Frame (p : Schema.Program) (f : Schema.Func) (a : Mutex.Start) : Prop where
  caller : EchoParent.Caller p f a.data.host.calls
  saved : a.data.host.calls.saved = []
  back : a.data.host.calls.live.back = []
  held : a.aux = Mutex.Accept.fixed

structure Local (p : Schema.Program) (f : Schema.Func) (s : Store) (fd : Int) (cap : Nat) :
    Prop extends EchoParent.Before s fd cap where
  shape : typed p f s = true
  mutex : s.locals[12]? = some empty
  counter : s.locals[17]? = some empty

theorem Local.write {i : Nat} {ty : Schema.Ty} {val : Raw.Full.Value}
    (live : Local p f s fd cap) (lo : 18 ≤ i) (hi : i ≤ 22) (decl : field f i ty = true)
    (fits : Raw.Full.fits p true 64 ty val = true) (free : val.owners = []) :
    Local p f (EchoReceive.put s i val) fd cap := by
  refine ⟨⟨live.toClean.write _ free,live.positive,live.signed,
    (putOther (by omega : i ≠ 3)).trans live.limit,
    (putOther (by omega : i ≠ 5)).trans live.listener,?_⟩,
    assigned live.shape decl fits,(putOther (by omega : i ≠ 12)).trans live.mutex,
    (putOther (by omega : i ≠ 17)).trans live.counter⟩
  unfold HostLive.available
  rw [putOther (by omega : i ≠ 26)]
  exact live.avail

theorem Frame.valid (base : Frame p f a) (localOK : Local p f s fd cap)
    (c : Raw.Config Raw.Window) :
    Calls.shape p (Mutex.movedTo a c s).data.host.calls = true ∧
      vacant (Mutex.movedTo a c s).data = true := by
  simp only [Calls.shape,Calls.State.acts,Mutex.movedTo,HostBox.commit,Machine.put,base.saved,
    List.all_cons,base.caller.active,base.caller.fn,localOK.shape,vacant,
    localOK.mutex,localOK.counter]
  simp

theorem start (h : Context p req r x q addr cap) (source : Layout p r.parent (code r x q) z)
    (positive : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    Frame p r.parent a ∧ Local p r.parent (store a) (descriptor x addr) cap ∧
      (store a).locals[20]? = some empty := by
  intro a
  have time : (position r x q y).ticks < req.budget.steps := by
    obtain ⟨_,_,called,_⟩ := (Constructor.prepared mk).source
    exact called.room
  have which := (FirstWrap.Renew.slot h (Both.options source.counter) filled time mk).1
  obtain ⟨move,shape⟩ := Decision.moved h filled
  have read := (Constructor.prepared mk).read
  rw [which] at read
  have eq : j.rest = EchoReceive.put (payload r x addr y) 7 empty :=
    (Prod.mk.inj (Option.some.inj (read.symm.trans move))).2
  have clean : EchoParent.Clean j.rest := by
    have init := h.clean.2.2.write 7 (show empty.owners = [] by simp [empty,Raw.Full.Value.owners,Raw.Full.Kind.owns])
    rw [eq]
    constructor
    · constructor
      · simpa [payload,EchoReceive.put] using init.width
      · simpa [payload,EchoReceive.put,List.set_set] using init.owners
    · simpa [payload,EchoReceive.put] using init.inside
    · rfl
  have unused (i : Nat) (lo : 8 ≤ i) (hi : i ≤ 30) : j.rest.locals[i]? = some empty := by
    have width : 30 < r.parent.locals.length :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Limit.layout h.first
        (Bool.and_eq_true_iff.mp h.ready).1).2.1).1
    rw [eq]
    simp [payload,tested,stored,got,Limit.pair,Limit.result,Limit.port,Limit.before,Reader.receive,Reader.put,
      EchoReceive.put,Reader.prepared h.first.shape.ready,fresh,show i < r.parent.locals.length by omega,
      show 7 ≠ i by omega,show 6 ≠ i by omega,show 5 ≠ i by omega,show 4 ≠ i by omega,
      show 3 ≠ i by omega,show 2 ≠ i by omega,show 1 ≠ i by omega,show 0 ≠ i by omega]
  have lim : j.rest.locals[3]? = some (number cap .U64) := by
    simp [eq,payload,tested,stored,got,EchoReceive.put,h.frame.limit]
  have listen : j.rest.locals[5]? = some (number (descriptor x addr) .I64) := by
    have slot := h.clean.1.atSlot (by decide : 5 ≤ 30) (number (descriptor x addr) .I64)
    simpa [eq,payload,tested,stored,EchoReceive.put] using slot
  have avail : HostLive.available j.rest 26 = true := by
    unfold HostLive.available
    rw [unused 26 (by decide) (by decide)]
  have typedSlot : typed p r.parent j.rest = true := by rw [eq]; exact shape
  exact ⟨⟨⟨h.first.shape.caller,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨⟨clean,positive,EchoParent.signed _ _,lim,listen,avail⟩,typedSlot,
      unused 12 (by decide) (by decide),unused 17 (by decide) (by decide)⟩,
    unused 20 (by decide) (by decide)⟩

#print axioms Local.write
#print axioms Frame.valid
#print axioms start
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
