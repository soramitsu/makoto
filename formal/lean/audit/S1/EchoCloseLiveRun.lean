import EchoCloseLive

/-! Close from the worker's live slots after the lock. Typedness is
    deliberately local to the operands. Slots 1 and 2 still belong to
    the external handle table and the last store retains no owners. -/
namespace Makoto.S1.EchoClose
open Schema Raw HostLive EchoCounter
open Full hiding word
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {sp : Nat → Span} {code : Raw.Block}
    {s : Store} {socket parent : Int} {obs : Machine.Obs} {w : Effects.World}
    {a : EchoCounter.Site → Stmt} {m : Calls.State}

theorem Bundle.netStep (bundle : Bundle p f sp code a) (start : Live s socket parent)
    (fid : m.live.fid = 7) (views : m.live.views = []) (w : Effects.World) (rs : Machine.Tape obs) :
    let r := (rs 0 (net socket)).val
    Machine.perform p ⟨Machine.put m s,w,rs⟩ close =
      .ok {data := ⟨Machine.put m (closed s r.status),charged w,Machine.tail rs⟩} := by
  intro r
  have marked : Machine.marked p close = true := by
    have shape := bundle.shape
    simp only [layout,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at shape
    obtain ⟨_,g,found,⟨op,_⟩,_⟩ := shape
    simp [Machine.marked,close,found,(HostDispatch.metadataIff.mp op).1]
  have prep := start.prepared bundle.shape
  have call : Machine.check p (Machine.put m s) close = some (f,net socket) := by
    simp [Machine.check,Machine.put,fid,bundle.worker,prep,Machine.writable,views,guard]
  have actual : HostLive.step p f close obs s w r = some (closed s r.status,charged w) :=
    (completed prep).mpr ⟨(rs 0 (net socket)).property,rfl,rfl⟩
  rw [Machine.perform,if_pos marked]
  simp only [call]
  change (match HostLive.step p f close obs s w r with
    | none => .error .invalid
    | some (out,u) => .ok {data := ⟨Machine.put (Machine.put m s) out,u,Machine.tail rs⟩} : X (Machine.Change obs)) = _
  rw [actual]
  rfl

/-- Return from the original value-only worker activation to the
    awaiting closure. The worker receives no loans or result slot. -/
theorem Bundle.answer (bundle : Bundle p f sp code a) (free : Free s)
    (status old parent : Int) (up : Calls.Act) (rest : List Calls.Act) (room : Nat)
    (input : Calls.Oracle) :
    let v := last s status old parent
    let current : Calls.State := ⟨⟨7,v,[],[],none⟩,input,up::rest,room⟩
    Calls.answer p current v Full.unit =
      .ok {data := ⟨{up with store := {up.store with retired := v.retired ++ up.store.retired}},
        input,rest,room+1⟩} := by
  intro v current
  have header := bundle.input
  unfold EchoShared.interface at header
  split at header <;> try contradiction
  rename_i params ret
  have views : Calls.viewsOf f = [] := by rw [Calls.viewsOf,params]; rfl
  have loans : Calls.loansOf f = [] := by rw [Calls.loansOf,Calls.mutsOf,params]; rfl
  have done := bundle.finished free status old parent ⟨0,1⟩ input
  simp only [Calls.finish,Calls.boot,bundle.worker,views,loans,Bool.and_eq_true] at done
  have clear : (Calls.seen [] 0 v.locals).isEmpty = true := done.1.1.2
  have live : Full.unit.live = true := by simp [Full.unit,Full.Value.live,Full.Value.every,filled]
  have fit : fits p false 64 f.ret Full.unit = true := by rw [ret]; rfl
  simp [Calls.answer,current,bundle.worker,must,bind,Except.bind,Calls.collect,clear,live,fit,
    require,Calls.resume,Calls.restore,Calls.result,guard,pure,Except.pure]

#print axioms Bundle.netStep
#print axioms Bundle.answer
end Makoto.S1.EchoClose

namespace Makoto.S1.HostLive.EchoExit
open Schema Raw Full Goal EchoLockStep EchoClose
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt}
  {a b c : Span} {sp : Nat → Span} {atomic : EchoCounter.Site → Stmt}
  {s : Store} {m : Calls.State} {socket parent : Int} {rounds : Nat} {stopped : Bool}
  {w : Effects.World} {obs : Machine.Obs} {rs : Machine.Tape obs}
  {z : Config Window} {budget : Raw.Budget}

theorem liveAfter (start : EchoClose.Live s socket parent) (rounds : Nat) (stopped : Bool) :
    EchoClose.Live (updated s stopped rounds) socket parent := by
  cases stopped
  case true => exact start
  have h : EchoReceive.Free s := ⟨by have := start.capacity; omega,start.free⟩
  refine ⟨(preserves _ _ _ _ (by decide : 7 ≠ 0)).trans start.socketAt,start.signed,
    (preserves _ _ _ _ (by decide : 7 ≠ 3)).trans start.parentAt,?_,?_,?_,?_⟩
  · unfold available; rw [preserves _ _ _ _ (by decide : 7 ≠ 33)]; exact start.open33
  · unfold clear
    exact List.all_eq_true.mpr fun t mem => List.all_eq_true.mp start.tickets t
      (List.mem_filter.mp mem).1
  · simpa [updated,EchoReceive.put] using start.capacity
  · exact (h.put 7 (EchoReceive.bitFree _)).owners

theorem Link.liveRoute (link : Link p f x stmt a b c sp atomic)
    (pc : z.live.stack = afterLock x) (fid : m.live.fid = 7) (views : m.live.views = [])
    (start : EchoClose.Live s socket parent) (counter : s.locals[6]? = some (number rounds .U64))
    (flag : s.locals[18]? = some (bit stopped)) (w : Effects.World) (rs : Machine.Tape obs)
    (within : z.ticks + cost stopped ≤ budget.steps) :
    Ran p x c m s w rs rounds stopped ∧
    Raw.run machine p budget z (plan stopped rounds) = (.running,after z x stopped rounds) ∧
    EchoClose.Live (updated s stopped rounds) socket parent := by
  have who : EchoReceive.Caller p f m := ⟨link.lock.fn,fid,views,link.receive⟩
  have h : EchoReceive.Free s := ⟨by have := start.capacity; omega,start.free⟩
  refine ⟨⟨EchoReceive.ordinary who rfl (testStep f c flag),?_⟩,
    control link.shape pc p stopped (more rounds) within,liveAfter start rounds stopped⟩
  cases stopped
  case true =>
    exact EchoReceive.ordinary who rfl (show Full.perform f s (.Break 0) =
      .ok {data := s} from rfl)
  simp only [Bool.false_eq_true,if_false,updated]
  refine ⟨EchoReceive.ordinary who rfl (nextRound f h counter),?_⟩
  have ready := EchoReceive.putAt h (by decide : 7 ≤ 16) (bit (more rounds))
  simp [Machine.engine,Machine.ordinary,Machine.put,Calls.branch,link.shape.read,Full.branch,
    EchoReceive.copy ready (EchoReceive.bitLive ..) (EchoReceive.bitFree ..),who.views,require,
    bind,Except.bind,must,pure,Except.pure]
  rfl

theorem Link.liveFinish (link : Link p f x stmt a b c sp atomic)
    (pc : z.live.stack = afterLock x) (fid : m.live.fid = 7) (views : m.live.views = [])
    (start : EchoClose.Live s socket parent) (counter : s.locals[6]? = some (number rounds .U64))
    (flag : s.locals[18]? = some (bit stopped)) (w : Effects.World) (rs : Machine.Tape obs)
    (leave : again stopped rounds = false) (root : z.live.fid = 7) (ordinary : z.live.unlock = false)
    (within : z.ticks + cost stopped + EchoClose.cost (wake parent) ≤ budget.steps)
    (depth : z.saved.length ≤ budget.depth) :
    let v := updated s stopped rounds
    let r := (rs 0 (net socket)).val
    Ran p x c m s w rs rounds stopped ∧ EchoClose.Live v socket parent ∧
    exits z (cost stopped + EchoClose.cost (wake parent))
      (Raw.run machine p budget z (plan stopped rounds ++ choicesFor (wake parent))) ∧
    Machine.perform p ⟨Machine.put m v,w,rs⟩ EchoClose.close =
      .ok {data := ⟨Machine.put m (closed v r.status),charged w,Machine.tail rs⟩} ∧
    ∀ old, Data.inRange .U64 old = true →
      LiveDone p f v w obs r parent old ∧
        Calls.finish p (Calls.boot f 7 (last v r.status old parent) budget m.input) Full.unit = true := by
  intro v r
  obtain ⟨ran,walk,live⟩ := link.liveRoute pc fid views start counter flag w rs
    (budget := budget) (by omega)
  have position : (after z x stopped rounds).live.stack = [.block ⟨x.body,4⟩] := by
    unfold again at leave
    simp [after,advance,destination,leave]
  have out := finishPath (x := x) link.close.control
    (z := after z x stopped rounds) root ordinary position rfl parent within depth
  refine ⟨ran,live,?_,link.close.netStep live fid views w rs,?_⟩
  · rw [Raw.splice,walk]
    simp only [continuing,if_true]
    exact ⟨out.1.trans (Nat.add_assoc _ _ _),out.2⟩
  · exact fun old fits => ⟨live.steps link.close.shape (rs 0 (net socket)).property fits,
      link.close.finished live.free r.status old parent budget m.input⟩

#print axioms Link.liveRoute
#print axioms Link.liveFinish
end Makoto.S1.HostLive.EchoExit
