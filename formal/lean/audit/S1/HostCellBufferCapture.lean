import HostCellBufferControl

/-! Zero means that a positive read supplied an incomplete line.
    Preserve the buffered bytes and post the received count alongside
    the unchanged send counter, using the live worker's mutex handle. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def check (p : Schema.Program) : Bool :=
  EchoLock.program p && EchoLock.Record.recognized p &&
    (EchoLock.locate p).any fun pair => EchoLock.site pair.1

def request (w : Start) : EchoLock.Request :=
  ⟨1,number (used w) .U64,number 0 .U64⟩

def handles (v : Start) : EchoLock.Frame :=
  ⟨store v,fun i => match v.aux i with
    | some (.shared (.mutex j)) => some j
    | _ => none⟩

def update (v : Start) (c : Parser.Cursor) (m : WorkerTurn.Mem) : Start :=
  ⟨c,{v.data with host := m},v.aux⟩

structure AtLock (p : Schema.Program) (w v : Start) (b : EchoStart.Body)
    (stmt : Stmt) (q : Start) : Prop where
  state : q.ctrl = cursor v.ctrl b
  inside : q.ctrl.ticks ≤ 64
  below : q.ctrl.saved.length = 1
  framed : q.aux = Child.rights cells.mu cells.atom
  free : Separate q
  tape : q.data.host.tape = HostLive.Machine.tail w.data.host.tape
  world : q.data.host.world = Host.charge WorkerTurn.dataSite.call.op w.data.host.world
  got : (store q).locals[16]? = some (number (used w) .U64)
  sent : (store q).locals[17]? = some (number 0 .U64)
  count : (store q).locals[5]? = some (number (used w) .Usize)
  buffered : (store q).locals[4]? = some (EchoParse.input
    (EchoHandoff.received 1 (EchoStart.bytes 4096) 0 (WorkerTurn.first w)))
  stopped : (store q).locals[18]? = some (bit false)
  site : Raw.machine.fetch ⟨b.loop.body,16⟩ = some (stmt,⟨b.loop.body,17⟩)
  captured : EchoLock.capture p stmt (handles q) = some (request w)

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w z child v : Start} {t : Store}

theorem incomplete (read : Positive.Read w t) :
    Parser.length w = 0 ↔ used w < 4096 ∧ 10 ∉ prefixBytes w := by
  obtain ⟨len,_,_,width,_⟩ := Positive.bytes read
  have hit := List.idxOf_lt_length_iff (a := (10 : Int)) (l := prefixBytes w)
  rw [len] at hit
  rw [Parser.length,EchoFrameInput.expected,len,Nat.min_eq_right width]
  rw [← hit]
  split
  · omega
  · split <;> omega

private theorem located (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (ok : check p = true) :
    ∃ stmt, Raw.machine.fetch ⟨b.loop.body,16⟩ = some (stmt,⟨b.loop.body,17⟩) ∧
      EchoLock.site stmt = true := by
  have win : EchoLock.window p = some ⟨b.loop.body,16⟩ := by
    rw [EchoLock.window,point.worker.receive.worker]
    simp only [Option.bind_eq_bind,Option.bind_some,point.worker.body]
    rfl
  obtain ⟨⟨stmt,to⟩,found,site⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp ok).2
  simp only [EchoLock.locate,win,Option.bind_some] at found
  obtain ⟨s,atSite,eq⟩ := Option.map_eq_some_iff.mp
    (show Raw.advance ⟨b.loop.body,16⟩ = some (stmt,to) from found)
  cases eq
  exact ⟨stmt,found,site⟩

private theorem captured {stmt : Stmt} {s : EchoLock.Frame} {x y : Raw.Full.Value}
    (ok : check p = true) (matchSite : EchoLock.site stmt = true) (handle : s.mutex 1 = some 1)
    (left : Raw.Full.load s.store ⟨16,[]⟩ = some x)
    (right : Raw.Full.load s.store ⟨17,[]⟩ = some y)
    (fit : (fits p false 64 (.Int .U64) x && fits p false 64 (.Int .U64) y) = true) :
    EchoLock.capture p stmt s = some ⟨1,x,y⟩ := by
  have prog := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simp only [EchoLock.capture,prog,matchSite,Bool.and_self,handle,guard,
    show 0 < 1 by decide,ite_true,pure,bind,Option.bind,left,right,fit]

theorem reached (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (ok : check p = true)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (back : Parser.Restored w b inner t v)
    (emptyLine : Parser.length w = 0) :
    (∃ c m, run p 4 v.ctrl v.data.host = some (.cutoff c m) ∧ Limit v.ctrl v.data.host c m) ∨
    ∃ c m stmt, run p 4 v.ctrl v.data.host = some (.done c m) ∧
      AtLock p w v b stmt (update v c m) := by
  have live : v.data.host.calls.live.fid = 7 := by
    rw [back.host,Parser.back,Parser.context,d.service]
  have views : v.data.host.calls.live.views = [] := by
    rw [back.host,Parser.back,Parser.context,d.service]
  have who := point.caller live views
  have current : store v = Parser.returned w t := by rw [store,back.host]; rfl
  have clear : EchoFrameCall.Clear (store v) := by
    rw [current]
    have initial : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w)) := by
      simpa only [Nat.zero_add,used] using read.start.lent.1
    exact initial.write _ (EchoReceive.numberFree ..)
  have alive : (store v).locals[18]? = some (bit false) := by
    rw [current,Parser.returned,EchoFrameCall.same 18 (by decide)]
    exact read.start.running
  have got := back.answer
  rw [emptyLine] at got
  obtain ⟨s,trace,chosen⟩ := EchoFrameCall.branch (k := 0) who point.call.access.stop clear
    alive got sp v.data.host.world v.data.host.tape
  let mem : WorkerTurn.Mem := {v.data.host with calls := HostLive.Machine.put v.data.host.calls s}
  change EchoReceive.Trace p (EchoFrameCall.path sp 0) v.data.host mem at trace
  rcases branch point back.worker back.ticks.2 trace with cutoff|⟨time,done⟩
  · exact .inl cutoff
  obtain ⟨stmt,found,matchSite⟩ := located point ok
  obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
  have below : v.ctrl.saved.length = 1 := by rw [back.closure,ctrl]; rfl
  have low (i : Nat) (h : i < 18) : s.locals[i]? = t.locals[i]? := by
    rw [chosen.keep i h,current,Parser.returned,EchoFrameCall.same i (by omega)]
  have recv : s.locals[16]? = some (number (used w) .U64) := (low _ (by decide)).trans read.got
  have sent : s.locals[17]? = some (number (0 : Nat) .U64) :=
    (low _ (by decide)).trans read.start.previous
  refine .inr ⟨_,_,stmt,done,rfl,time,below,back.handles,?_,?_,?_,recv,sent,?_,?_,?_,found,?_⟩
  · intro i hit
    change (v.aux i).isSome = true at hit
    have lt : i < 18 := by
      rw [back.handles] at hit
      match i with
      | 0 | 1 | 2 => decide
      | _+3 => contradiction
    exact (chosen.keep i lt).trans (back.apart i hit)
  · change v.data.host.tape = _
    rw [back.host]
    rfl
  · change v.data.host.world = _
    rw [back.host]
    rfl
  · have usedNow := read.start.used
    rw [Nat.zero_add] at usedNow
    exact (low _ (by decide)).trans usedNow
  · exact (low _ (by decide)).trans read.start.array
  · exact chosen.stopped
  · have handle : (handles (update v (cursor v.ctrl b) mem)).mutex 1 = some 1 := by
      simp only [handles,update,back.handles]
      rfl
    have width := (Positive.bytes read).2.2.2.1
    exact captured ok matchSite handle (Worker.Posting.loaded recv) (Worker.Posting.loaded sent)
      (Bool.and_eq_true_iff.mpr ⟨Worker.Posting.typedWord width,Worker.Posting.typedWord (by decide)⟩)

#print axioms incomplete
#print axioms reached
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
