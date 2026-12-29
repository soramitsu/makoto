import HostCellShiftControl
import EchoWritebackCall

/-! The nested result returns the complete array, with the old sent
    prefix removed from its visible window. The two ordinary worker
    instructions and next guard consume no more host input. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open EchoFrameCall (headOp headState)

structure Input (p : Schema.Program) (f g : Func) (x : Route) (m : Calls.State) (s mid : Store)
    (xs : List Int) (u k acc : Nat) : Prop where
  site : Source x.inner x.j x.l
  lock : LockAt x.body
  caller : EchoReceive.Caller p f m
  write : EchoWriteback.Site p f g x.j x.l
  ordinary : g.intrinsic = none
  signature : Calls.signature g = true
  ready : EchoBuffer.Ready xs u
  entry : EchoWriteback.Entry s xs u k k acc
  counted : EchoWriteback.Counted s mid xs u k k acc

def localData (m : Calls.State) (s : Store) (z : Worker.IOState emptyObs) : Mem :=
  ⟨HostLive.Machine.put m s,z.world,z.tape⟩

structure Updated (p : Schema.Program) (m : Calls.State) (s mid : Store)
    (z : Worker.IOState emptyObs) (xs ys : List Int) (u k acc : Nat)
    (out : Calls.Good) (t : Store) : Prop where
  answer : Calls.answer p (EchoWriteback.child m mid xs.length out.memory.live.store)
    out.memory.live.store out.value = .ok {data := HostLive.Machine.put m (EchoWriteback.finish mid ys)}
  subtract : EchoReceive.Trace p usedPath (localData m (EchoWriteback.finish mid ys) z)
    (localData m t z)
  state : EchoWriteback.Done s t ys u k acc
  test : HostLive.Machine.perform p (localData m t z) (.Let 19 headOp) =
    .ok {data := localData m (headState t (u-k)) z}
  selectHead : (HostLive.Machine.engine emptyObs).branch (localData m (headState t (u-k)) z)
    (.Copy 19) = .ok {data := localData m (headState t (u-k)) z,advice := {condition := decide (0 < u-k)}}
  array : (headState t (u-k)).locals[4]? = some (EchoParse.input ys)
  used : (headState t (u-k)).locals[5]? = some (number (u-k : Nat) .Usize)
  sent : (headState t (u-k)).locals[17]? = some (number (acc+k : Nat) .U64)
  stopped : (headState t (u-k)).locals[18]? = some (bit false)
  before : ∀ i, i < 17 → i ≠ 4 → i ≠ 5 → (headState t (u-k)).locals[i]? = s.locals[i]?

variable {p : Schema.Program} {f g : Func} {x : Route} {m : Calls.State} {s mid : Store}
    {b : Raw.Budget} {xs ys : List Int} {u k acc : Nat} {code : Raw.Block} {out : Calls.Good}

theorem openCall (h : Input p f g x m s mid xs u k acc) (room : 0 < m.room)
    (z : Worker.IOState emptyObs) :
    HostLive.Machine.perform p (localData m mid z) shiftKind =
      .ok {data := ⟨EchoWriteback.child m mid xs.length (Raw.Full.Goal.loaded g (EchoShiftInput.args xs k u)),
        z.world,z.tape⟩} := by
  have loan := EchoWriteback.borrow h.write.target h.counted.toSlots h.counted.array
    h.counted.used h.counted.frame
  exact EchoWriteback.openStep h.caller room h.write.target h.ordinary h.signature loan z.world z.tape

theorem writeback (h : Input p f g x m s mid xs u k acc) (room : 0 < m.room)
    (ran : Returned p b (parent x) code m.input xs ys u k out) (z : Worker.IOState emptyObs) :
    Calls.prepare p g (EchoShiftInput.args xs k u) = some (Raw.Full.Goal.loaded g (EchoShiftInput.args xs k u)) ∧
    ∃ t, Updated p m s mid z xs ys u k acc out t := by
  have shift : EchoBuffer.Shift p m.input xs u k ys :=
    ⟨b,fuel b code,out,ran.execution,⟨ran.value,ran.array,ran.ready,ran.suffix⟩,ran.verified⟩
  obtain ⟨_,t,trace,done⟩ := EchoWriteback.advance h.caller h.write.access h.write.target
    h.entry h.counted h.ready shift z.world z.tape
  have len := h.ready.sized.trans ran.ready.sized.symm
  have resume := EchoWriteback.resume h.counted.toSlots m.live h.caller.views ys
  rw [← len,← ran.value] at resume
  obtain ⟨prep,answer⟩ := EchoWriteback.returned room h.write.target ran.verified
    (EchoWriteback.collectAll ran.array) resume
  obtain ⟨head,copy⟩ := EchoFrameCall.beginHead (w := z.world) (rs := z.tape)
    h.caller done.toSlots done.used
  refine ⟨prep,t,answer,trace,done,head,?_,(EchoReceive.putOther (by decide : 19 ≠ 4)).trans done.array,
    (EchoReceive.putOther (by decide : 19 ≠ 5)).trans done.used,
    (EchoReceive.putOther (by decide : 19 ≠ 17)).trans done.counter,
    (EchoReceive.putOther (by decide : 19 ≠ 18)).trans done.running,?_⟩
  · simp only [HostLive.Machine.engine,HostLive.Machine.ordinary,localData,HostLive.Machine.put,
      Calls.branch,Calls.moved,Raw.Full.branch,copy,must,require,bind,Except.bind,pure,Except.pure]
    rfl
  · intro i lt ne4 ne5
    exact (EchoReceive.putOther (by omega : 19 ≠ i)).trans (done.before _ lt ne4 ne5)

#print axioms openCall
#print axioms writeback
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
